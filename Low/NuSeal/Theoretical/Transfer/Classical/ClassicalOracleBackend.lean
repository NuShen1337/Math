import Theoretical.Primitives.ClassicalOracleBackendPrimitives
import Theoretical.Transfer.FiniteSequentialLaw

set_option backward.isDefEq.respectTransparency false

/-!
# Structural lowering of an oracle DAG to one actual NAND DAG

Every syntactic oracle site reserves a disjoint block of one complete uniform
raw tape. All gates of the supplied primitive circuit are inlined once; an
enable wire masks its outputs. These deterministic NAND gates are not external
oracle, encryption, or coupling calls. The source execution still has exactly
its original guarded transcript. Disabled raw tape blocks remain in the sample
space and integrate out. No good-event restriction is used anywhere.

One extra fair bit supplies a wire for constant synthesis, including when the
original input and all primitive tape lengths are zero. Both seed values give
exactly the same output, and the bit is counted explicitly.
-/
namespace NuSeal.ClassicalOracleBackend
open EncodedOracleDAG FiniteRealLaw

variable {σ : Signature}

def coins (impl : Implementation σ) {n w : Nat} (p : Program σ n w) : Nat :=
  p.oracleCost (fun op => (impl op).coins)

/-- Deterministic tape semantics of precisely the source constructors. -/
def run (impl : Implementation σ) {n w : Nat} (p : Program σ n w)
    (x : Bits n) (tape : Bits (coins impl p)) : Bits w :=
  match p with
  | .inputs _ => x
  | .const prev bit => appendBit (run impl prev x tape) bit
  | .nand prev left right =>
      let a := run impl prev x tape
      appendBit a (!(a left && a right))
  | .oracle prev op args enable =>
      siteRun impl op args enable
        (run impl prev x (fun i => tape (i.castAdd (impl op).coins)))
        (fun i => tape (i.natAdd (coins impl prev)))

/-- Lower into an ambient raw-input vector. Input and tape maps are only wire
indices. This interface never carries a host-function gate or a semantic law. -/
def lower (impl : Implementation σ) {n w r : Nat} (p : Program σ n w)
    (input : Fin n → Fin r) (seed : Fin r) (tape : Fin (coins impl p) → Fin r) :
    NCircuit r w :=
  match p with
  | .inputs _ => NandArithmetic.Circuit.select input
  | .const prev bit =>
      (lower impl prev input seed tape).fanout
        ((Gates.constant bit).relabel (fun _ => seed))
  | .nand prev left right =>
      (lower impl prev input seed tape).comp (Gates.appendNand left right)
  | .oracle prev op args enable =>
      ((lower impl prev input seed (fun i => tape (i.castAdd (impl op).coins))).fanout
        (NandArithmetic.Circuit.select (fun i => tape (i.natAdd (coins impl prev))))).comp
          (site impl op args enable)

/-- Pointwise correctness on every raw tape and both possible seed bits. -/
theorem eval_lower (impl : Implementation σ) {n w r : Nat} (p : Program σ n w)
    (input : Fin n → Fin r) (seed : Fin r) (tape : Fin (coins impl p) → Fin r)
    (x : Bits r) :
    (lower impl p input seed tape).eval x = run impl p (x ∘ input) (x ∘ tape) := by
  induction p with
  | inputs => rfl
  | const prev bit ih =>
      simp only [lower, NandArithmetic.Circuit.eval_fanout,
        NandArithmetic.Circuit.eval_relabel, ih, run]
      have h : (Gates.constant bit).eval (x ∘ fun _ : Fin 1 => seed) =
          fun _ : Fin 1 => bit := by funext i; simp
      rw [h, append_singleton]
  | nand prev left right ih =>
      simp only [lower, NandArithmetic.Circuit.eval_comp, ih, Gates.eval_appendNand, run]
  | oracle prev op args enable ih =>
      simp only [lower, NandArithmetic.Circuit.eval_comp, NandArithmetic.Circuit.eval_fanout,
        NandArithmetic.Circuit.eval_select, ih, eval_site, run, Function.comp_def]

/-- Actual NAND gate count, derived structurally. Disabled sites still charge
their inlined gates, so a branch can never hide its code or running time. -/
def gateCount (impl : Implementation σ) {n w : Nat} (p : Program σ n w) : Nat :=
  match p with
  | .inputs _ => 0
  | .const prev bit => gateCount impl prev + Gates.constantCost bit
  | .nand prev _ _ => gateCount impl prev + 1
  | .oracle prev op _ _ => gateCount impl prev + (impl op).circuit.gates +
      2 * σ.outputArity op

@[simp] theorem gates_lower (impl : Implementation σ) {n w r : Nat}
    (p : Program σ n w) (input : Fin n → Fin r) (seed : Fin r)
    (tape : Fin (coins impl p) → Fin r) :
    (lower impl p input seed tape).gates = gateCount impl p := by
  induction p with
  | inputs => rfl
  | const prev bit ih => simp [lower, gateCount, ih]
  | nand prev left right ih => simp [lower, gateCount, ih]
  | oracle prev op args enable ih => simp [lower, gateCount, ih, Nat.add_assoc]

theorem gateCount_le (impl : Implementation σ) {n w : Nat} (p : Program σ n w) :
    gateCount impl p ≤ 3 * p.constants + p.gates +
      p.oracleCost (fun op => (impl op).circuit.gates + 2 * σ.outputArity op) := by
  induction p with
  | inputs => simp [gateCount, Program.constants, Program.gates, Program.oracleCost]
  | const prev bit ih =>
      have hb : Gates.constantCost bit ≤ 3 := by cases bit <;> decide
      simp only [gateCount, Program.constants, Program.gates, Program.oracleCost]
      omega
  | nand prev left right ih =>
      simp only [gateCount, Program.constants, Program.gates, Program.oracleCost]
      omega
  | oracle prev op args enable ih =>
      simp only [gateCount, Program.constants, Program.gates, Program.oracleCost]
      omega

/-- Exact complete law of deterministic execution on the reserved raw tape. -/
theorem run_law (impl : Implementation σ) {n w : Nat} (p : Program σ n w)
    (x : Bits n) :
    (uniform (Bits (coins impl p))).map (run impl p x) = p.eval (semantics impl) x := by
  induction p with
  | inputs =>
      apply eq_of_expect_eq
      intro test
      simp [run, Program.eval, expect_map, expect_const]
  | const prev bit ih =>
      apply eq_of_expect_eq
      intro test
      have h := congrArg (fun μ : FiniteRealLaw (Bits _) =>
        μ.expect (fun a => test (appendBit a bit))) ih
      simpa only [run, Program.eval, expect_map, coins, Program.oracleCost] using h
  | nand prev left right ih =>
      apply eq_of_expect_eq
      intro test
      have h := congrArg (fun μ : FiniteRealLaw (Bits _) =>
        μ.expect (fun a => test (appendBit a (!(a left && a right))))) ih
      simpa only [run, Program.eval, expect_map, coins, Program.oracleCost] using h
  | oracle prev op args enable ih =>
      apply eq_of_expect_eq
      intro test
      rw [expect_map]
      change (uniform (Bits (coins impl prev + (impl op).coins))).expect _ = _
      rw [expect_uniform_append]
      simp only [run, Fin.append_left, Fin.append_right]
      have hs (a : Bits _) := congrArg (fun μ => μ.expect test)
        (siteRun_law impl op args enable a)
      simp only [expect_map] at hs
      simp_rw [hs]
      have h := congrArg (fun μ : FiniteRealLaw (Bits _) => μ.expect (fun a =>
        (if a enable then ((semantics impl) op (fun i => a (args i))).map (Fin.append a)
         else FiniteRealLaw.pure (Fin.append a (fun _ => false))).expect test)) ih
      simpa only [Program.eval, expect_map, expect_bind] using h

/-- Input order is original input, one arbitrary seed, then all site tapes. -/
def compileProgram (impl : Implementation σ) {n w : Nat} (p : Program σ n w) :
    NCircuit (n + (1 + coins impl p)) w :=
  lower impl p (Fin.castAdd (1 + coins impl p)) ((0 : Fin (1 + coins impl p)).natAdd n)
    (fun i => (i.natAdd 1).natAdd n)

def rawInput {n c : Nat} (x : Bits n) (seed : Bool) (tape : Bits c) : Bits (n + (1 + c)) :=
  Fin.append x (Fin.append (fun _ : Fin 1 => seed) tape)

@[simp] theorem eval_compileProgram (impl : Implementation σ) {n w : Nat}
    (p : Program σ n w) (x : Bits n) (seed : Bool) (tape : Bits (coins impl p)) :
    (compileProgram impl p).eval (rawInput x seed tape) = run impl p x tape := by
  simp [compileProgram, eval_lower, rawInput, Function.comp_def]

@[simp] theorem gates_compileProgram (impl : Implementation σ) {n w : Nat}
    (p : Program σ n w) : (compileProgram impl p).gates = gateCount impl p :=
  gates_lower impl p _ _ _

/-- Output selection introduces no gates and preserves the source output width. -/
def compile (impl : Implementation σ) {n m : Nat} (c : EncodedOracleDAG.Circuit σ n m) :
    NCircuit (n + (1 + coins impl c.program)) m :=
  (compileProgram impl c.program).mapOutput c.output

@[simp] theorem gates_compile (impl : Implementation σ) {n m : Nat}
    (c : EncodedOracleDAG.Circuit σ n m) : (compile impl c).gates = gateCount impl c.program := by
  simp [compile]

def randomness (impl : Implementation σ) {n m : Nat}
    (c : EncodedOracleDAG.Circuit σ n m) : Nat := 1 + coins impl c.program

noncomputable def outputLaw (impl : Implementation σ) {n m : Nat}
    (c : EncodedOracleDAG.Circuit σ n m) (x : Bits n) : FiniteRealLaw (Bits m) :=
  (uniform (Bits (randomness impl c))).map (fun tape =>
    (compile impl c).eval (Fin.append x tape))

/-- The complete output law agrees, including all failures and zero-weight outcomes. -/
theorem outputLaw_eq (impl : Implementation σ) {n m : Nat}
    (c : EncodedOracleDAG.Circuit σ n m) (x : Bits n) :
    outputLaw impl c x = c.eval (semantics impl) x := by
  apply eq_of_expect_eq
  intro test
  simp only [outputLaw, randomness, expect_map]
  rw [expect_uniform_append]
  have hp := congrArg (fun μ : FiniteRealLaw (Bits c.wires) =>
    μ.expect (fun a => test (fun i => a (c.output i)))) (run_law impl c.program x)
  simp only [expect_map] at hp
  have he (seed : Bits 1) (tape : Bits (coins impl c.program)) :
      (compile impl c).eval (Fin.append x (Fin.append seed tape)) =
        fun i => run impl c.program x tape (c.output i) := by
    have hseed : seed = fun _ : Fin 1 => seed 0 := by
      funext i
      rw [Subsingleton.elim i 0]
    rw [hseed]
    change (compileProgram impl c.program).eval (rawInput x (seed 0) tape) ∘ c.output = _
    rw [eval_compileProgram]
    rfl
  simp_rw [he]
  rw [expect_const]
  simpa only [EncodedOracleDAG.Circuit.eval, expect_map] using hp

theorem outputLaw_execute (impl : Implementation σ) {n m : Nat}
    (c : EncodedOracleDAG.Circuit σ n m) (x : Bits n) :
    outputLaw impl c x = (c.execute (semantics impl) x).outputLaw := by
  rw [c.execute_outputLaw, outputLaw_eq]

/-- Existing honest primitive laws are retained when their individual concrete
implementations have been proved to match. This is a local primitive refinement,
not a whole-DAG correctness or time field. -/
theorem outputLaw_eq_of_primitives (impl : Implementation σ) (sem : Semantics σ)
    (h : ∀ op x, (impl op).law x = sem op x) {n m : Nat}
    (c : EncodedOracleDAG.Circuit σ n m) (x : Bits n) :
    outputLaw impl c x = c.eval sem x := by
  have he : semantics impl = sem := by
    funext op x
    exact h op x
  rw [outputLaw_eq, he]

/-- The uniform vector in the backend is exactly sequential fair-bit sampling. -/
theorem fair_bits_law (impl : Implementation σ) {n m : Nat}
    (c : EncodedOracleDAG.Circuit σ n m) :
    ordered (fun _ : Fin (randomness impl c) => uniform Bool) =
      uniform (Bits (randomness impl c)) := ordered_fair_bits _

end NuSeal.ClassicalOracleBackend
