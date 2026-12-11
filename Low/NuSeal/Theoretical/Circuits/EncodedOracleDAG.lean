import Theoretical.Transfer.KernelExecutionCore

/-!
# Reconstructed finite bit-wire oracle DAG

This is new source reconstructed after the v7 snapshot, not a recovered copy of
the missing post-v7 modules. The syntax has only input wires, a single constant
wire, a two-input NAND gate, and a guarded call to a fixed finite signature.
There are no arbitrary host-function, correctness, or running-time fields.

The interpretation is relative to finite real-valued oracle laws. It does not
assert that those laws have a classical, quantum, uniform, or efficient
realization. A disabled call appends zero wires without sampling the oracle and
without producing an event. Events contain the operation and its actual input.
-/
namespace NuSeal.EncodedOracleDAG

abbrev Bits (n : Nat) := Fin n → Bool

/-- The operation identifiers and their arities are fixed before the DAG. -/
structure Signature where
  Op : Type
  finite : Fintype Op
  inputArity : Op → Nat
  outputArity : Op → Nat

attribute [instance] Signature.finite

abbrev Semantics (σ : Signature) :=
  (op : σ.Op) → Bits (σ.inputArity op) → FiniteRealLaw (Bits (σ.outputArity op))

abbrev Event (σ : Signature) := (op : σ.Op) × Bits (σ.inputArity op)

/-- Every reference points to an already existing bit wire. -/
inductive Program (σ : Signature) : Nat → Nat → Type
  | inputs (n : Nat) : Program σ n n
  | const {n w : Nat} (prev : Program σ n w) (bit : Bool) : Program σ n (w + 1)
  | nand {n w : Nat} (prev : Program σ n w) (left right : Fin w) :
      Program σ n (w + 1)
  | oracle {n w : Nat} (prev : Program σ n w) (op : σ.Op)
      (args : Fin (σ.inputArity op) → Fin w) (enable : Fin w) :
      Program σ n (w + σ.outputArity op)

def appendBit {w : Nat} (a : Bits w) (b : Bool) : Bits (w + 1) :=
  Fin.lastCases b a

@[simp] theorem appendBit_old {w : Nat} (a : Bits w) (b : Bool) (i : Fin w) :
    appendBit a b i.castSucc = a i := by simp [appendBit]

@[simp] theorem appendBit_new {w : Nat} (a : Bits w) (b : Bool) :
    appendBit a b (Fin.last w) = b := by simp [appendBit]

open KernelExecutionCore

/-- One physical oracle site. The false branch has singleton execution space. -/
noncomputable def oracleStep {σ : Signature} (sem : Semantics σ)
    {w : Nat} (op : σ.Op) (args : Fin (σ.inputArity op) → Fin w)
    (enable : Fin w) (a : Bits w) : Execution (Event σ) (Bits (w + σ.outputArity op)) :=
  if a enable then
    Execution.map (Fin.append a)
      (Execution.call (sem op (fun i => a (args i))) ⟨op, fun i => a (args i)⟩)
  else Execution.pure (Fin.append a (fun _ => false))

/-- Disabled calls do not even have an oracle-outcome coordinate. -/
theorem oracleStep_disabled {σ : Signature} (sem : Semantics σ)
    {w : Nat} (op : σ.Op) (args : Fin (σ.inputArity op) → Fin w)
    (enable : Fin w) (a : Bits w) (h : a enable = false) :
    oracleStep sem op args enable a =
      Execution.pure (Fin.append a (fun _ => false)) := by
  simp [oracleStep, h]

theorem oracleStep_enabled {σ : Signature} (sem : Semantics σ)
    {w : Nat} (op : σ.Op) (args : Fin (σ.inputArity op) → Fin w)
    (enable : Fin w) (a : Bits w) (h : a enable = true) :
    oracleStep sem op args enable a =
      Execution.map (Fin.append a)
        (Execution.call (sem op (fun i => a (args i))) ⟨op, fun i => a (args i)⟩) := by
  simp [oracleStep, h]

theorem oracleStep_output_old {σ : Signature} (sem : Semantics σ)
    {w : Nat} (op : σ.Op) (args : Fin (σ.inputArity op) → Fin w)
    (enable : Fin w) (a : Bits w)
    (s : (oracleStep sem op args enable a).Space) (i : Fin w) :
    (oracleStep sem op args enable a).output s (i.castAdd (σ.outputArity op)) = a i := by
  revert s
  cases h : a enable
  · rw [oracleStep_disabled sem op args enable a h]
    simp [Execution.pure]
  · rw [oracleStep_enabled sem op args enable a h]
    simp [Execution.map, Execution.call]

theorem oracleStep_events_disabled {σ : Signature} (sem : Semantics σ)
    {w : Nat} (op : σ.Op) (args : Fin (σ.inputArity op) → Fin w)
    (enable : Fin w) (a : Bits w) (h : a enable = false)
    (s : (oracleStep sem op args enable a).Space) :
    (oracleStep sem op args enable a).events s = [] := by
  revert s
  rw [oracleStep_disabled sem op args enable a h]
  simp [Execution.pure]

theorem oracleStep_events_enabled {σ : Signature} (sem : Semantics σ)
    {w : Nat} (op : σ.Op) (args : Fin (σ.inputArity op) → Fin w)
    (enable : Fin w) (a : Bits w) (h : a enable = true)
    (s : (oracleStep sem op args enable a).Space) :
    (oracleStep sem op args enable a).events s = [⟨op, fun i => a (args i)⟩] := by
  revert s
  rw [oracleStep_enabled sem op args enable a h]
  simp [Execution.map, Execution.call]

namespace Program

variable {σ : Signature}

noncomputable def execute (sem : Semantics σ) {n w : Nat}
    (p : Program σ n w) (x : Bits n) : Execution (Event σ) (Bits w) :=
  match p with
  | .inputs _ => Execution.pure x
  | .const prev bit => Execution.map (fun a => appendBit a bit) (prev.execute sem x)
  | .nand prev left right =>
      Execution.map (fun a => appendBit a (!(a left && a right))) (prev.execute sem x)
  | .oracle prev op args enable =>
      Execution.bind (prev.execute sem x) (oracleStep sem op args enable)

/-- Direct denotational interpretation of this concrete bit-wire syntax. -/
noncomputable def eval (sem : Semantics σ) {n w : Nat}
    (p : Program σ n w) (x : Bits n) : FiniteRealLaw (Bits w) :=
  match p with
  | .inputs _ => FiniteRealLaw.pure x
  | .const prev bit => (prev.eval sem x).map (fun a => appendBit a bit)
  | .nand prev left right =>
      (prev.eval sem x).map (fun a => appendBit a (!(a left && a right)))
  | .oracle prev op args enable =>
      (prev.eval sem x).bind (fun a =>
        if a enable then (sem op (fun i => a (args i))).map (Fin.append a)
        else FiniteRealLaw.pure (Fin.append a (fun _ => false)))

theorem execute_outputLaw (sem : Semantics σ) {n w : Nat}
    (p : Program σ n w) (x : Bits n) : (p.execute sem x).outputLaw = p.eval sem x := by
  induction p with
  | inputs => exact Execution.outputLaw_pure x
  | const prev bit ih =>
      simp only [execute, eval, Execution.outputLaw_map, ih]
  | nand prev left right ih =>
      simp only [execute, eval, Execution.outputLaw_map, ih]
  | oracle prev op args enable ih =>
      simp only [execute, eval, Execution.outputLaw_bind, ih]
      congr 1
      funext a
      cases h : a enable <;>
        simp [oracleStep, h, Execution.outputLaw_pure, Execution.outputLaw_map,
          Execution.outputLaw_call]

/-- Exact original input locations; no source bit is reconstructed from a law. -/
def inputWire {n w : Nat} (p : Program σ n w) : Fin n → Fin w :=
  match p with
  | .inputs _ => id
  | .const prev _ => fun i => (prev.inputWire i).castSucc
  | .nand prev _ _ => fun i => (prev.inputWire i).castSucc
  | .oracle prev op _ _ => fun i => (prev.inputWire i).castAdd (σ.outputArity op)

/-- Every complete path, including zero-weight paths, retains the input bits. -/
theorem execute_inputWire (sem : Semantics σ) {n w : Nat}
    (p : Program σ n w) (x : Bits n) (s : (p.execute sem x).Space) (i : Fin n) :
    (p.execute sem x).output s (p.inputWire i) = x i := by
  induction p with
  | inputs => rfl
  | const prev bit ih =>
      simpa only [execute, Execution.map, inputWire, appendBit_old] using ih s
  | nand prev left right ih =>
      simpa only [execute, Execution.map, inputWire, appendBit_old] using ih s
  | oracle prev op args enable ih =>
      change (oracleStep sem op args enable _).output s.2
        ((prev.inputWire i).castAdd (σ.outputArity op)) = x i
      rw [oracleStep_output_old]
      exact ih s.1

theorem eval_expect_inputWire (sem : Semantics σ) {n w : Nat}
    (p : Program σ n w) (x : Bits n) (test : Bits n → Bits w → ℝ) :
    (p.eval sem x).expect (fun a => test (fun i => a (p.inputWire i)) a) =
      (p.eval sem x).expect (test x) := by
  rw [← execute_outputLaw]
  simp only [Execution.outputLaw, FiniteRealLaw.expect_map]
  apply FiniteRealLaw.expect_congr
  intro s
  have h : (fun i => (p.execute sem x).output s (p.inputWire i)) = x := by
    funext i
    exact p.execute_inputWire sem x s i
  rw [h]

theorem eval_inputWire (sem : Semantics σ) {n w : Nat}
    (p : Program σ n w) (x : Bits n) :
    (p.eval sem x).map (fun a i => a (p.inputWire i)) = FiniteRealLaw.pure x := by
  apply FiniteRealLaw.eq_of_expect_eq
  intro test
  rw [FiniteRealLaw.expect_map, FiniteRealLaw.expect_pure]
  rw [eval_expect_inputWire sem p x (fun a _ => test a)]
  exact FiniteRealLaw.expect_const _ _

def constants {n w : Nat} (p : Program σ n w) : Nat :=
  match p with
  | .inputs _ => 0
  | .const prev _ => prev.constants + 1
  | .nand prev _ _ => prev.constants
  | .oracle prev _ _ _ => prev.constants

def gates {n w : Nat} (p : Program σ n w) : Nat :=
  match p with
  | .inputs _ => 0
  | .const prev _ => prev.gates
  | .nand prev _ _ => prev.gates + 1
  | .oracle prev _ _ _ => prev.gates

def calls {n w : Nat} (p : Program σ n w) : Nat :=
  match p with
  | .inputs _ => 0
  | .const prev _ => prev.calls
  | .nand prev _ _ => prev.calls
  | .oracle prev _ _ _ => prev.calls + 1

def oracleWires {n w : Nat} (p : Program σ n w) : Nat :=
  match p with
  | .inputs _ => 0
  | .const prev _ => prev.oracleWires
  | .nand prev _ _ => prev.oracleWires
  | .oracle prev op _ _ => prev.oracleWires + σ.outputArity op

/-- Sum of declared primitive prices over sites, independently of enable bits.
This charges no primitive realization or classical controller without a proof. -/
def oracleCost (price : σ.Op → Nat) {n w : Nat} (p : Program σ n w) : Nat :=
  match p with
  | .inputs _ => 0
  | .const prev _ => prev.oracleCost price
  | .nand prev _ _ => prev.oracleCost price
  | .oracle prev op _ _ => prev.oracleCost price + price op

theorem wire_count {n w : Nat} (p : Program σ n w) :
    w = n + p.constants + p.gates + p.oracleWires := by
  induction p with
  | inputs => simp [constants, gates, oracleWires]
  | const prev bit ih => simp only [constants, gates, oracleWires]; omega
  | nand prev left right ih => simp only [constants, gates, oracleWires]; omega
  | oracle prev op args enable ih => simp only [constants, gates, oracleWires]; omega

/-- Oracle sites are a structural upper bound on events, even off support. -/
theorem execute_events_length_le (sem : Semantics σ) {n w : Nat}
    (p : Program σ n w) (x : Bits n) (s : (p.execute sem x).Space) :
    ((p.execute sem x).events s).length ≤ p.calls := by
  induction p with
  | inputs => simp [execute, Execution.pure, calls]
  | const prev bit ih => exact ih s
  | nand prev left right ih => exact ih s
  | oracle prev op args enable ih =>
      have hp := ih s.1
      change (_ ++ (oracleStep sem op args enable _).events s.2).length ≤ prev.calls + 1
      rw [List.length_append]
      have hs : ((oracleStep sem op args enable
          ((prev.execute sem x).output s.1)).events s.2).length ≤ 1 := by
        cases h : (prev.execute sem x).output s.1 enable
        · rw [oracleStep_events_disabled sem op args enable _ h]
          simp
        · rw [oracleStep_events_enabled sem op args enable _ h]
          simp
      omega

/-- Weighted cost of every actual transcript is bounded by its concrete sites. -/
theorem execute_traceCost_le (sem : Semantics σ) (price : σ.Op → Nat) {n w : Nat}
    (p : Program σ n w) (x : Bits n) (s : (p.execute sem x).Space) :
    traceCost (fun e : Event σ => price e.1) ((p.execute sem x).events s) ≤
      p.oracleCost price := by
  induction p with
  | inputs => simp [execute, Execution.pure, oracleCost]
  | const prev bit ih => exact ih s
  | nand prev left right ih => exact ih s
  | oracle prev op args enable ih =>
      have hp := ih s.1
      change traceCost _ (_ ++ (oracleStep sem op args enable _).events s.2) ≤
        prev.oracleCost price + price op
      rw [traceCost_append]
      have hs : traceCost (fun e : Event σ => price e.1)
          ((oracleStep sem op args enable ((prev.execute sem x).output s.1)).events s.2) ≤
          price op := by
        cases h : (prev.execute sem x).output s.1 enable
        · rw [oracleStep_events_disabled sem op args enable _ h]
          simp
        · rw [oracleStep_events_enabled sem op args enable _ h]
          simp
      omega

end Program

/-- Output selection is wire indexing only. -/
structure Circuit (σ : Signature) (n m : Nat) where
  wires : Nat
  program : Program σ n wires
  output : Fin m → Fin wires

namespace Circuit
variable {σ : Signature} {n m : Nat}

noncomputable def execute (sem : Semantics σ) (c : Circuit σ n m) (x : Bits n) :
    Execution (Event σ) (Bits m) :=
  Execution.map (fun a i => a (c.output i)) (c.program.execute sem x)

noncomputable def eval (sem : Semantics σ) (c : Circuit σ n m) (x : Bits n) :
    FiniteRealLaw (Bits m) := (c.program.eval sem x).map (fun a i => a (c.output i))

theorem execute_outputLaw (sem : Semantics σ) (c : Circuit σ n m) (x : Bits n) :
    (c.execute sem x).outputLaw = c.eval sem x := by
  simp only [execute, eval, Execution.outputLaw_map, Program.execute_outputLaw]

theorem execute_transcriptLaw_output (sem : Semantics σ) (c : Circuit σ n m)
    (x : Bits n) :
    (c.execute sem x).transcriptLaw.map (fun t => t.val.1) = c.eval sem x :=
  (Execution.transcriptLaw_output _).trans (c.execute_outputLaw sem x)

def select (indices : Fin m → Fin n) : Circuit σ n m :=
  ⟨n, .inputs n, indices⟩

end Circuit

end NuSeal.EncodedOracleDAG
