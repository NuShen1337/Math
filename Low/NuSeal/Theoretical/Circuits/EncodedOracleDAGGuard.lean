import Theoretical.Circuits.EncodedOracleDAGTrace

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-!
# Global input guard for the reconstructed finite oracle DAG

This is a new reconstruction. The last input bit is a global enable. At each
oracle site the compiler inserts precisely two NAND gates computing the AND of
the persistent global input and that site's original local enable. All original
wires remain available through explicit selectors; no host-function gate is
introduced. A false global enable suppresses every event on every complete path.
-/
namespace NuSeal.EncodedOracleDAG
open KernelExecutionCore FiniteRealLaw

namespace Guard

def read {w m : Nat} (indices : Fin m → Fin w) (a : Bits w) : Bits m :=
  fun i => a (indices i)

@[simp] theorem read_apply {w m : Nat} (indices : Fin m → Fin w)
    (a : Bits w) (i : Fin m) : read indices a i = a (indices i) := rfl

@[simp] theorem read_initial {n : Nat} (x : Bits n) (b : Bool) :
    read Fin.castSucc (appendBit x b) = x := by
  funext i
  exact appendBit_old x b i

def extendOne {w m : Nat} (indices : Fin m → Fin w) : Fin (m + 1) → Fin (w + 1) :=
  Fin.lastCases (Fin.last w) (fun i => (indices i).castSucc)

def extendMany {w m k : Nat} (indices : Fin m → Fin w) :
    Fin (m + k) → Fin (w + k) :=
  Fin.append (fun i => (indices i).castAdd k) (Fin.natAdd w)

@[simp] theorem read_extendOne {w m : Nat} (indices : Fin m → Fin w)
    (a : Bits w) (b : Bool) :
    read (extendOne indices) (appendBit a b) = appendBit (read indices a) b := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;>
    simp [read, extendOne, appendBit]

@[simp] theorem read_extendMany {w m k : Nat} (indices : Fin m → Fin w)
    (a : Bits w) (b : Bits k) :
    read (extendMany indices) (Fin.append a b) = Fin.append (read indices a) b := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [read, extendMany]

/-- The two concrete NAND output values. -/
def andValues {w : Nat} (a : Bits w) (global localEnable : Fin w) : Bits (w + 2) :=
  appendBit (appendBit a (!(a global && a localEnable))) (a global && a localEnable)

@[simp] theorem andValues_old {w : Nat} (a : Bits w) (global localEnable i : Fin w) :
    andValues a global localEnable i.castSucc.castSucc = a i := by simp [andValues]

@[simp] theorem andValues_new {w : Nat} (a : Bits w) (global localEnable : Fin w) :
    andValues a global localEnable (Fin.last (w + 1)) = (a global && a localEnable) := by
  simp [andValues]

def andProgram {σ : Signature} {n w : Nat} (p : Program σ n w)
    (global localEnable : Fin w) : Program σ n (w + 2) :=
  .nand (.nand p global localEnable) (Fin.last w) (Fin.last w)

theorem execute_andProgram {σ : Signature} (sem : Semantics σ) {n w : Nat}
    (p : Program σ n w) (global localEnable : Fin w) (x : Bits n) :
    (andProgram p global localEnable).execute sem x =
      Execution.map (fun a => andValues a global localEnable) (p.execute sem x) := by
  simp [andProgram, Program.execute, Execution.map, andValues]

@[simp] theorem execute_andProgram_output {σ : Signature} (sem : Semantics σ)
    {n w : Nat} (p : Program σ n w) (global localEnable : Fin w) (x : Bits n)
    (s : (p.execute sem x).Space) :
    ((andProgram p global localEnable).execute sem x).output s =
      andValues ((p.execute sem x).output s) global localEnable := by
  simp [andProgram, Program.execute, Execution.map, andValues]

def pushConst {σ : Signature} {n m : Nat} (c : Circuit σ n m) (bit : Bool) :
    Circuit σ n (m + 1) :=
  ⟨c.wires + 1, .const c.program bit, extendOne c.output⟩

def pushNand {σ : Signature} {n m : Nat} (c : Circuit σ n m) (l r : Fin m) :
    Circuit σ n (m + 1) :=
  ⟨c.wires + 1, .nand c.program (c.output l) (c.output r), extendOne c.output⟩

/-- Two new NAND sites followed by the original oracle site exactly once. -/
def pushOracle {σ : Signature} {n m : Nat} (c : Circuit σ (n + 1) m)
    (op : σ.Op) (args : Fin (σ.inputArity op) → Fin m) (enable : Fin m) :
    Circuit σ (n + 1) (m + σ.outputArity op) :=
  ⟨c.wires + 2 + σ.outputArity op,
    .oracle (andProgram c.program (c.program.inputWire (Fin.last n)) (c.output enable))
      op (fun i => (c.output (args i)).castSucc.castSucc) (Fin.last (c.wires + 1)),
    extendMany (fun i => (c.output i).castSucc.castSucc)⟩

@[simp] theorem read_andValues {w m : Nat} (indices : Fin m → Fin w)
    (a : Bits w) (global localEnable : Fin w) :
    read (fun i => (indices i).castSucc.castSucc) (andValues a global localEnable) =
      read indices a := by
  funext i
  simp [read]

@[simp] theorem read_twoBits {w m : Nat} (indices : Fin m → Fin w)
    (a : Bits w) (b d : Bool) :
    read (fun i => (indices i).castSucc.castSucc) (appendBit (appendBit a b) d) =
      read indices a := by
  funext i
  simp [read]

end Guard

namespace Program
variable {σ : Signature}

/-- Add one last input bit and retain a selector for every original wire. -/
def guard {n : Nat} : {w : Nat} → Program σ n w → Circuit σ (n + 1) w
  | _, .inputs _ => ⟨n + 1, .inputs (n + 1), Fin.castSucc⟩
  | _, .const prev bit => Guard.pushConst prev.guard bit
  | _, .nand prev left right => Guard.pushNand prev.guard left right
  | _, .oracle prev op args enable => Guard.pushOracle prev.guard op args enable

@[simp] theorem guard_constants {n w : Nat} (p : Program σ n w) :
    p.guard.program.constants = p.constants := by
  induction p <;>
    simp_all [guard, Guard.pushConst, Guard.pushNand, Guard.pushOracle,
      Guard.andProgram, constants]

@[simp] theorem guard_gates {n w : Nat} (p : Program σ n w) :
    p.guard.program.gates = p.gates + 2 * p.calls := by
  induction p <;>
    simp_all [guard, Guard.pushConst, Guard.pushNand, Guard.pushOracle,
      Guard.andProgram, gates, calls] <;> omega

@[simp] theorem guard_calls {n w : Nat} (p : Program σ n w) :
    p.guard.program.calls = p.calls := by
  induction p <;>
    simp_all [guard, Guard.pushConst, Guard.pushNand, Guard.pushOracle,
      Guard.andProgram, calls]

@[simp] theorem guard_oracleWires {n w : Nat} (p : Program σ n w) :
    p.guard.program.oracleWires = p.oracleWires := by
  induction p <;>
    simp_all [guard, Guard.pushConst, Guard.pushNand, Guard.pushOracle,
      Guard.andProgram, oracleWires]

@[simp] theorem guard_oracleCost (price : σ.Op → Nat) {n w : Nat}
    (p : Program σ n w) : p.guard.program.oracleCost price = p.oracleCost price := by
  induction p <;>
    simp_all [guard, Guard.pushConst, Guard.pushNand, Guard.pushOracle,
      Guard.andProgram, oracleCost]

theorem guard_wires {n w : Nat} (p : Program σ n w) :
    p.guard.wires = w + 1 + 2 * p.calls := by
  have h₁ := p.wire_count
  have h₂ := p.guard.program.wire_count
  rw [guard_constants, guard_gates, guard_oracleWires] at h₂
  omega

/-- All complete paths are silent when the last input bit is false. -/
theorem guard_execute_false_events (sem : Semantics σ) {n w : Nat}
    (p : Program σ n w) (x : Bits n)
    (s : (p.guard.program.execute sem (appendBit x false)).Space) :
    (p.guard.program.execute sem (appendBit x false)).events s = [] := by
  induction p with
  | inputs => rfl
  | const prev bit ih => exact ih s
  | nand prev left right ih => exact ih s
  | @oracle w prev op args enable ih =>
      let c := prev.guard
      let global := c.program.inputWire (Fin.last n)
      let localEnable := c.output enable
      let a := (c.program.execute sem (appendBit x false)).output s.1
      have hg : a global = false := by
        simpa [a, global] using c.program.execute_inputWire sem (appendBit x false) s.1
          (Fin.last n)
      have hvalue :
          ((Guard.andProgram c.program global localEnable).execute sem
            (appendBit x false)).output s.1 (Fin.last (c.wires + 1)) = false := by
        simp only [Guard.andProgram, execute, Execution.map, appendBit_new]
        change (!(!(a global && a localEnable) && !(a global && a localEnable))) = false
        simp [hg]
      change _ ++ (oracleStep sem op
        (fun i => (c.output (args i)).castSucc.castSucc)
        (Fin.last (c.wires + 1)) _).events s.2 = []
      rw [oracleStep_events_disabled _ _ _ _ _ hvalue, List.append_nil]
      exact ih s.1

end Program

namespace Guard
variable {σ : Signature}

/-- Observe the selected old wires together with the actual ordered transcript. -/
noncomputable def traceObserved {n m : Nat} (sem : Semantics σ)
    (c : Circuit σ n m) (x : Bits n) (test : Bits m → List (Event σ) → ℝ) : ℝ :=
  c.program.observe sem x (fun a es => test (read c.output a) es)

theorem traceObserved_pushConst {n m : Nat} (sem : Semantics σ)
    (c : Circuit σ n m) (x : Bits n) (bit : Bool)
    (test : Bits (m + 1) → List (Event σ) → ℝ) :
    traceObserved sem (pushConst c bit) x test =
      traceObserved sem c x (fun a es => test (appendBit a bit) es) := by
  simp only [traceObserved, pushConst, Program.observe_const, read_extendOne]

theorem traceObserved_pushNand {n m : Nat} (sem : Semantics σ)
    (c : Circuit σ n m) (x : Bits n) (l r : Fin m)
    (test : Bits (m + 1) → List (Event σ) → ℝ) :
    traceObserved sem (pushNand c l r) x test =
      traceObserved sem c x (fun a es => test (appendBit a (!(a l && a r))) es) := by
  simp only [traceObserved, pushNand, Program.observe_nand, read_extendOne, read_apply]

theorem traceObserved_pushOracle_true {n m : Nat} (sem : Semantics σ)
    (c : Circuit σ (n + 1) m) (x : Bits n) (op : σ.Op)
    (args : Fin (σ.inputArity op) → Fin m) (enable : Fin m)
    (test : Bits (m + σ.outputArity op) → List (Event σ) → ℝ) :
    traceObserved sem (pushOracle c op args enable) (appendBit x true) test =
      traceObserved sem c (appendBit x true) (fun a es =>
        if a enable then (sem op (fun i => a (args i))).expect
          (fun b => test (Fin.append a b) (es ++ [⟨op, fun i => a (args i)⟩]))
        else test (Fin.append a (fun _ => false)) es) := by
  simp only [traceObserved, pushOracle, Program.observe_oracle, andProgram,
    Program.observe_nand]
  unfold Program.observe
  apply expect_congr
  intro s
  have hg := c.program.execute_inputWire sem (appendBit x true) s (Fin.last n)
  simp only [appendBit_new] at hg
  cases he : (c.program.execute sem (appendBit x true)).output s (c.output enable) <;>
    simp [hg, he]

/-- Evaluate the original selected wires under a real-valued test. -/
noncomputable def observed {n m : Nat} (sem : Semantics σ)
    (c : Circuit σ n m) (x : Bits n) (test : Bits m → ℝ) : ℝ :=
  (c.program.execute sem x).law.expect
    (fun s => test (read c.output ((c.program.execute sem x).output s)))

theorem observed_eq_traceObserved {n m : Nat} (sem : Semantics σ)
    (c : Circuit σ n m) (x : Bits n) (test : Bits m → ℝ) :
    observed sem c x test = traceObserved sem c x (fun a _ => test a) := rfl

theorem observed_eq_eval {n m : Nat} (sem : Semantics σ)
    (c : Circuit σ n m) (x : Bits n) (test : Bits m → ℝ) :
    observed sem c x test = (c.eval sem x).expect test := by
  rw [← Circuit.execute_outputLaw]
  simp only [observed, Circuit.execute, Execution.outputLaw, Execution.map, expect_map]
  rfl

theorem observed_pushConst {n m : Nat} (sem : Semantics σ)
    (c : Circuit σ n m) (x : Bits n) (bit : Bool) (test : Bits (m + 1) → ℝ) :
    observed sem (pushConst c bit) x test =
      observed sem c x (fun a => test (appendBit a bit)) := by
  simp only [observed, pushConst, Program.execute, Execution.map, read_extendOne]

theorem observed_pushNand {n m : Nat} (sem : Semantics σ)
    (c : Circuit σ n m) (x : Bits n) (l r : Fin m) (test : Bits (m + 1) → ℝ) :
    observed sem (pushNand c l r) x test =
      observed sem c x (fun a => test (appendBit a (!(a l && a r)))) := by
  simp only [observed, pushNand, Program.execute, Execution.map, read_extendOne, read_apply]

theorem observed_pushOracle_true {n m : Nat} (sem : Semantics σ)
    (c : Circuit σ (n + 1) m) (x : Bits n) (op : σ.Op)
    (args : Fin (σ.inputArity op) → Fin m) (enable : Fin m)
    (test : Bits (m + σ.outputArity op) → ℝ) :
    observed sem (pushOracle c op args enable) (appendBit x true) test =
      observed sem c (appendBit x true) (fun a =>
        (if a enable then (sem op (fun i => a (args i))).map (Fin.append a)
        else FiniteRealLaw.pure (Fin.append a (fun _ => false))).expect test) := by
  rw [observed_eq_traceObserved, traceObserved_pushOracle_true]
  unfold traceObserved observed Program.observe
  apply expect_congr
  intro s
  cases he : (c.program.execute sem (appendBit x true)).output s (c.output enable) <;>
    simp [he, expect_map]

end Guard

namespace Program
variable {σ : Signature}

/-- A true global input preserves the joint law as tested against arbitrary
real-valued functions of the old wires and complete chronological event list. -/
theorem guard_traceObserved_true (sem : Semantics σ) {n w : Nat}
    (p : Program σ n w) (x : Bits n) (test : Bits w → List (Event σ) → ℝ) :
    Guard.traceObserved sem p.guard (appendBit x true) test = p.observe sem x test := by
  induction p with
  | inputs =>
      simp [guard, Guard.traceObserved]
  | const prev bit ih =>
      simpa only [guard, Guard.traceObserved_pushConst, observe_const] using
        ih (fun a es => test (appendBit a bit) es)
  | nand prev left right ih =>
      simpa only [guard, Guard.traceObserved_pushNand, observe_nand] using
        ih (fun a es => test (appendBit a (!(a left && a right))) es)
  | oracle prev op args enable ih =>
      change Guard.traceObserved sem (Guard.pushOracle prev.guard op args enable)
        (appendBit x true) test = _
      rw [Guard.traceObserved_pushOracle_true, observe_oracle]
      exact ih _

theorem guard_observed_true (sem : Semantics σ) {n w : Nat}
    (p : Program σ n w) (x : Bits n) (test : Bits w → ℝ) :
    Guard.observed sem p.guard (appendBit x true) test = (p.eval sem x).expect test := by
  rw [Guard.observed_eq_traceObserved, guard_traceObserved_true]
  change (p.execute sem x).law.expect (fun s => test ((p.execute sem x).output s)) = _
  rw [← execute_outputLaw]
  simp only [Execution.outputLaw, expect_map]

/-- The entire old-wire law is preserved when the new input enable is true. -/
theorem guard_eval_true (sem : Semantics σ) {n w : Nat}
    (p : Program σ n w) (x : Bits n) :
    p.guard.eval sem (appendBit x true) = p.eval sem x := by
  apply eq_of_expect_eq
  intro test
  rw [← Guard.observed_eq_eval]
  exact guard_observed_true sem p x test

end Program

namespace Circuit
variable {σ : Signature} {n m : Nat}

/-- Guard every oracle site while preserving this circuit's original outputs. -/
def guard (c : Circuit σ n m) : Circuit σ (n + 1) m :=
  ⟨c.program.guard.wires, c.program.guard.program,
    fun i => c.program.guard.output (c.output i)⟩

@[simp] theorem guard_constants (c : Circuit σ n m) :
    c.guard.program.constants = c.program.constants := c.program.guard_constants

@[simp] theorem guard_gates (c : Circuit σ n m) :
    c.guard.program.gates = c.program.gates + 2 * c.program.calls := c.program.guard_gates

@[simp] theorem guard_calls (c : Circuit σ n m) :
    c.guard.program.calls = c.program.calls := c.program.guard_calls

@[simp] theorem guard_oracleWires (c : Circuit σ n m) :
    c.guard.program.oracleWires = c.program.oracleWires := c.program.guard_oracleWires

@[simp] theorem guard_oracleCost (price : σ.Op → Nat) (c : Circuit σ n m) :
    c.guard.program.oracleCost price = c.program.oracleCost price :=
  c.program.guard_oracleCost price

theorem guard_wires (c : Circuit σ n m) :
    c.guard.wires = c.wires + 1 + 2 * c.program.calls := c.program.guard_wires

theorem guard_eval_true (sem : Semantics σ) (c : Circuit σ n m) (x : Bits n) :
    c.guard.eval sem (appendBit x true) = c.eval sem x := by
  have h := congrArg (fun μ : FiniteRealLaw (Bits c.wires) =>
    μ.map (fun a i => a (c.output i))) (c.program.guard_eval_true sem x)
  simpa only [guard, eval, law_map_map] using h

/-- No event at all, regardless of which complete execution path is selected. -/
theorem guard_execute_false_events (sem : Semantics σ) (c : Circuit σ n m)
    (x : Bits n) (s : (c.guard.execute sem (appendBit x false)).Space) :
    (c.guard.execute sem (appendBit x false)).events s = [] :=
  c.program.guard_execute_false_events sem x s

theorem guard_execute_false_traceCost (sem : Semantics σ) (c : Circuit σ n m)
    (x : Bits n) (price : Event σ → Nat)
    (s : (c.guard.execute sem (appendBit x false)).Space) :
    traceCost price ((c.guard.execute sem (appendBit x false)).events s) = 0 := by
  rw [guard_execute_false_events, traceCost_nil]

theorem guard_execute_true_outputLaw (sem : Semantics σ)
    (c : Circuit σ n m) (x : Bits n) :
    (c.guard.execute sem (appendBit x true)).outputLaw = c.eval sem x := by
  rw [execute_outputLaw, guard_eval_true]

theorem guard_execute_true_observe (sem : Semantics σ) (c : Circuit σ n m)
    (x : Bits n) (test : Bits m → List (Event σ) → ℝ) :
    (c.guard.execute sem (appendBit x true)).law.expect (fun s =>
      test ((c.guard.execute sem (appendBit x true)).output s)
        ((c.guard.execute sem (appendBit x true)).events s)) =
    (c.execute sem x).law.expect (fun s =>
      test ((c.execute sem x).output s) ((c.execute sem x).events s)) := by
  simpa only [Guard.traceObserved, Program.observe, guard, execute, Execution.map,
    Guard.read] using
    c.program.guard_traceObserved_true sem x (fun a es => test (fun i => a (c.output i)) es)

end Circuit

/-! Small executable-shape regression examples. They quantify over every oracle
law and every path rather than assuming successful or positive-weight runs. -/
namespace GuardExamples

def oneBitSignature : Signature :=
  ⟨Unit, inferInstance, fun _ => 1, fun _ => 1⟩

/-- Input 0 is the actual argument; input 1 is the original local enable. -/
def oneCall : Program oneBitSignature 2 3 :=
  .oracle (.inputs 2) () (fun _ => 0) 1

def sourceInput (argument localEnable : Bool) : Bits 2 :=
  appendBit (fun _ : Fin 1 => argument) localEnable

@[simp] theorem sourceInput_zero (argument localEnable : Bool) :
    sourceInput argument localEnable 0 = argument := by
  change appendBit (fun _ : Fin 1 => argument) localEnable (0 : Fin 1).castSucc = argument
  exact appendBit_old _ _ _

@[simp] theorem sourceInput_one (argument localEnable : Bool) :
    sourceInput argument localEnable 1 = localEnable := by
  change appendBit (fun _ : Fin 1 => argument) localEnable (Fin.last 1) = localEnable
  exact appendBit_new _ _

@[simp] theorem guardedInput_local (argument localEnable global : Bool) :
    appendBit (sourceInput argument localEnable) global 1 = localEnable := by
  change appendBit (sourceInput argument localEnable) global (1 : Fin 2).castSucc = _
  rw [appendBit_old, sourceInput_one]

@[simp] theorem guardedInput_global (argument localEnable global : Bool) :
    appendBit (sourceInput argument localEnable) global 2 = global := by
  change appendBit (sourceInput argument localEnable) global (Fin.last 2) = _
  exact appendBit_new _ _

theorem oneCall_guard_gates : oneCall.guard.program.gates = 2 := by
  simp [oneCall, Program.gates, Program.calls]

theorem oneCall_guard_counts :
    oneCall.guard.program.constants = 0 ∧
    oneCall.guard.program.calls = 1 ∧
    oneCall.guard.program.oracleWires = 1 ∧ oneCall.guard.wires = 6 := by
  simp [Program.guard_wires, oneCall, oneBitSignature, Program.constants,
    Program.calls, Program.oracleWires]

/-- Both enables true: exactly the original operation with the actual bit. -/
theorem oneCall_enabled_events (sem : Semantics oneBitSignature) (argument : Bool)
    (s : (oneCall.guard.program.execute sem
      (appendBit (sourceInput argument true) true)).Space) :
    (oneCall.guard.program.execute sem
      (appendBit (sourceInput argument true) true)).events s =
        [⟨(), fun _ => argument⟩] := by
  change [] ++ (oracleStep sem () _ _ _).events s.2 = _
  rw [List.nil_append, oracleStep_events_enabled _ _ _ _ _ (by
    rw [Guard.execute_andProgram_output, Guard.andValues_new]
    simp [Program.guard, Program.inputWire, Program.execute, Execution.pure])]
  simp only [Guard.execute_andProgram_output, Guard.andValues_old,
    Program.guard, Program.execute, Execution.pure, appendBit_old, sourceInput_zero]

/-- The global false input suppresses the event for either local-enable value. -/
theorem oneCall_disabled_events (sem : Semantics oneBitSignature)
    (argument localEnable : Bool)
    (s : (oneCall.guard.program.execute sem
      (appendBit (sourceInput argument localEnable) false)).Space) :
    (oneCall.guard.program.execute sem
      (appendBit (sourceInput argument localEnable) false)).events s = [] :=
  oneCall.guard_execute_false_events sem (sourceInput argument localEnable) s

/-- A true global input still respects the original site's false local enable. -/
theorem oneCall_local_disabled_events (sem : Semantics oneBitSignature)
    (argument : Bool)
    (s : (oneCall.guard.program.execute sem
      (appendBit (sourceInput argument false) true)).Space) :
    (oneCall.guard.program.execute sem
      (appendBit (sourceInput argument false) true)).events s = [] := by
  change [] ++ (oracleStep sem () _ _ _).events s.2 = []
  rw [List.nil_append, oracleStep_events_disabled _ _ _ _ _ (by
    rw [Guard.execute_andProgram_output, Guard.andValues_new]
    simp [Program.guard, Program.inputWire, Program.execute, Execution.pure])]

end GuardExamples
end NuSeal.EncodedOracleDAG
