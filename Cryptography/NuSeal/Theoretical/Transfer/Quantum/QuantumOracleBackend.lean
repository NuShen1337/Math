import Theoretical.Primitives.QuantumOracleBackendPrimitives

/-!
# Lowering bit-wire oracle DAGs to fresh quantum instrument circuits

`Controller` is finite circuit syntax, with constants, NANDs, bounded wiring,
and fresh measured blocks containing their actual finite gate code. There is
no constructor taking an oracle kernel or arbitrary classical continuation.
The fresh-block operation allocates zero private registers, loads classical
input, runs the supplied instruction code, reads classical output and discards
the quantum register. A false guard does none of those quantum operations.

This is an operational classically controlled instrument circuit model. The
semantic interpreter uses amplitudes to define Born probabilities; it is not
claimed that classically calculating those amplitudes is efficient. The actual
flattening into one fixed-width instruction list is provided separately by
`QuantumOracleBackendFlatDAG`; no particular quantum Turing machine is used.
-/
namespace NuSeal.QuantumOracleBackend
open EncodedOracleDAG FiniteRealLaw KernelExecutionCore

/-- One genuine finite quantum call, with every internal measurement path. -/
noncomputable def Primitive.execute {a b : Nat} (p : Primitive a b) (x : Bits a) :
    Execution Unit (Bits b) where
  Space := p.code.Trace
  finite := inferInstance
  law := p.traceLaw x
  output path := p.readOutput (p.code.run (p.initial x) path)
  events _ := [()]

@[simp] theorem Primitive.execute_outputLaw {a b : Nat}
    (p : Primitive a b) (x : Bits a) : (p.execute x).outputLaw = p.law x := rfl

/-- Closed executable controller data. No whole-wrapper admission is a field. -/
inductive Controller : Nat → Nat → Type
  | inputs (n : Nat) : Controller n n
  | const {n w : Nat} (prev : Controller n w) (bit : Bool) : Controller n (w + 1)
  | nand {n w : Nat} (prev : Controller n w) (left right : Fin w) : Controller n (w + 1)
  | fresh {n w a b : Nat} (prev : Controller n w) (body : Primitive a b)
      (args : Fin a → Fin w) (enable : Fin w) : Controller n (w + b)

/-- No quantum state crosses this boundary. Each enabled call starts at zero. -/
noncomputable def freshStep {w a b : Nat} (p : Primitive a b)
    (args : Fin a → Fin w) (enable : Fin w) (x : Bits w) :
    Execution Unit (Bits (w + b)) :=
  if x enable then Execution.map (Fin.append x) (p.execute (fun i => x (args i)))
  else Execution.pure (Fin.append x (fun _ => false))

theorem freshStep_disabled {w a b : Nat} (p : Primitive a b)
    (args : Fin a → Fin w) (enable : Fin w) (x : Bits w) (h : x enable = false) :
    freshStep p args enable x = Execution.pure (Fin.append x (fun _ => false)) := by
  simp [freshStep, h]

theorem freshStep_outputLaw {w a b : Nat} (p : Primitive a b)
    (args : Fin a → Fin w) (enable : Fin w) (x : Bits w) :
    (freshStep p args enable x).outputLaw =
      if x enable then (p.law (fun i => x (args i))).map (Fin.append x)
      else FiniteRealLaw.pure (Fin.append x (fun _ => false)) := by
  cases h : x enable <;>
    simp [freshStep, h, Execution.outputLaw_pure, Execution.outputLaw_map]

namespace Controller

noncomputable def execute {n w : Nat} (p : Controller n w) (x : Bits n) :
    Execution Unit (Bits w) :=
  match p with
  | .inputs _ => Execution.pure x
  | .const prev bit => Execution.map (fun a => appendBit a bit) (prev.execute x)
  | .nand prev left right =>
      Execution.map (fun a => appendBit a (!(a left && a right))) (prev.execute x)
  | .fresh prev body args enable => Execution.bind (prev.execute x) (freshStep body args enable)

/-- Actual quantum-code length, counted even when a site is disabled. -/
def quantumInstructions {n w : Nat} (p : Controller n w) : Nat :=
  match p with
  | .inputs _ => 0
  | .const prev _ => prev.quantumInstructions
  | .nand prev _ _ => prev.quantumInstructions
  | .fresh prev body _ _ => prev.quantumInstructions + body.code.length

def freshCalls {n w : Nat} (p : Controller n w) : Nat :=
  match p with
  | .inputs _ => 0
  | .const prev _ => prev.freshCalls
  | .nand prev _ _ => prev.freshCalls
  | .fresh prev _ _ _ => prev.freshCalls + 1

/-- Statically reserved private workspace; reuse may reduce this bound. -/
def quantumWires {n w : Nat} (p : Controller n w) : Nat :=
  match p with
  | .inputs _ => 0
  | .const prev _ => prev.quantumWires
  | .nand prev _ _ => prev.quantumWires
  | .fresh prev body _ _ => prev.quantumWires + (body.quantumExtra + 1)

end Controller

variable {σ : Signature}

/-- Syntactic substitution by actual primitive code, with no semantic admission. -/
def lower (impl : Implementation σ) {n w : Nat}
    (p : EncodedOracleDAG.Program σ n w) : Controller n w :=
  match p with
  | .inputs _ => .inputs _
  | .const prev bit => .const (lower impl prev) bit
  | .nand prev left right => .nand (lower impl prev) left right
  | .oracle prev op args enable => .fresh (lower impl prev) (impl op) args enable

/-- Complete Born output law, for all inputs and every failure/disabled branch. -/
theorem lower_outputLaw (impl : Implementation σ) {n w : Nat}
    (p : EncodedOracleDAG.Program σ n w) (x : Bits n) :
    ((lower impl p).execute x).outputLaw = p.eval (semantics impl) x := by
  induction p with
  | inputs => exact Execution.outputLaw_pure x
  | const prev bit ih =>
      simp only [lower, Controller.execute, EncodedOracleDAG.Program.eval,
        Execution.outputLaw_map, ih]
  | nand prev left right ih =>
      simp only [lower, Controller.execute, EncodedOracleDAG.Program.eval,
        Execution.outputLaw_map, ih]
  | oracle prev op args enable ih =>
      simp only [lower, Controller.execute, EncodedOracleDAG.Program.eval,
        Execution.outputLaw_bind, ih, freshStep_outputLaw, semantics]

@[simp] theorem lower_quantumInstructions (impl : Implementation σ) {n w : Nat}
    (p : EncodedOracleDAG.Program σ n w) :
    (lower impl p).quantumInstructions = p.oracleCost (fun op => (impl op).code.length) := by
  induction p <;> simp_all [lower, Controller.quantumInstructions,
    EncodedOracleDAG.Program.oracleCost]

@[simp] theorem lower_freshCalls (impl : Implementation σ) {n w : Nat}
    (p : EncodedOracleDAG.Program σ n w) : (lower impl p).freshCalls = p.calls := by
  induction p <;> simp_all [lower, Controller.freshCalls, EncodedOracleDAG.Program.calls]

@[simp] theorem lower_quantumWires (impl : Implementation σ) {n w : Nat}
    (p : EncodedOracleDAG.Program σ n w) :
    (lower impl p).quantumWires = p.oracleCost (fun op => (impl op).quantumExtra + 1) := by
  induction p <;> simp_all [lower, Controller.quantumWires,
    EncodedOracleDAG.Program.oracleCost]

structure Circuit (n m : Nat) where
  wires : Nat
  program : Controller n wires
  output : Fin m → Fin wires

noncomputable def Circuit.execute {n m : Nat} (c : Circuit n m) (x : Bits n) :
    Execution Unit (Bits m) :=
  Execution.map (fun a i => a (c.output i)) (c.program.execute x)

def compile (impl : Implementation σ) {n m : Nat}
    (c : EncodedOracleDAG.Circuit σ n m) : Circuit n m :=
  ⟨c.wires, lower impl c.program, c.output⟩

theorem compile_outputLaw (impl : Implementation σ) {n m : Nat}
    (c : EncodedOracleDAG.Circuit σ n m) (x : Bits n) :
    ((compile impl c).execute x).outputLaw = c.eval (semantics impl) x := by
  simp only [compile, Circuit.execute, Execution.outputLaw_map,
    EncodedOracleDAG.Circuit.eval, lower_outputLaw]

end NuSeal.QuantumOracleBackend
