import Theoretical.Circuits.EncodedOracleDAG
import Theoretical.Circuits.NandArithmetic
import Theoretical.Probability.FiniteVariation

/-!
# Concrete classical implementations of finite bit oracles

An implementation consists only of a finite fair-tape length and an actual
NAND circuit. Its probability kernel is derived, not a supplied field. This
interface does not realize arbitrary real-weight kernels or quantum states.
The NAND constant construction works for both values of an extra seed bit.
-/
namespace NuSeal.ClassicalOracleBackend
open EncodedOracleDAG FiniteRealLaw
open scoped BigOperators

abbrev NCircuit := NandArithmetic.Circuit

/-- The whole raw tape is supplied even when some of its bits are unused. -/
structure Primitive (inputs outputs : Nat) where
  coins : Nat
  circuit : NCircuit (inputs + coins) outputs

def Primitive.run {a b : Nat} (p : Primitive a b) (x : Bits a)
    (tape : Bits p.coins) : Bits b := p.circuit.eval (Fin.append x tape)

noncomputable def Primitive.law {a b : Nat} (p : Primitive a b)
    (x : Bits a) : FiniteRealLaw (Bits b) := (uniform (Bits p.coins)).map (p.run x)

abbrev Implementation (σ : Signature) :=
  (op : σ.Op) → Primitive (σ.inputArity op) (σ.outputArity op)

noncomputable def semantics {σ : Signature} (impl : Implementation σ) : Semantics σ :=
  fun op => (impl op).law

/-- Concatenation is a bijection on all tapes, including empty tape blocks. -/
def appendEquiv (a b : Nat) : (Bits a × Bits b) ≃ Bits (a + b) where
  toFun t := Fin.append t.1 t.2
  invFun t := (fun i => t (i.castAdd b), fun i => t (i.natAdd a))
  left_inv t := by simp
  right_inv t := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

/-- Statically reserved blocks are independent under one complete uniform tape. -/
theorem uniform_append (a b : Nat) :
    uniform (Bits (a + b)) = (uniform (Bits a)).bind
      (fun x => (uniform (Bits b)).map (Fin.append x)) := by
  rw [← uniform_map_equivalence (appendEquiv a b), uniform_prod]
  apply eq_of_expect_eq
  intro test
  simp only [expect_map, expect_joint, expect_bind, appendEquiv]
  rfl

theorem expect_uniform_append (a b : Nat) (test : Bits (a + b) → ℝ) :
    (uniform (Bits (a + b))).expect test = (uniform (Bits a)).expect
      (fun x => (uniform (Bits b)).expect (fun y => test (Fin.append x y))) := by
  rw [uniform_append]
  simp only [expect_bind, expect_map]

theorem append_singleton {w : Nat} (a : Bits w) (bit : Bool) :
    Fin.append a (fun _ : Fin 1 => bit) = appendBit a bit := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change Fin.append a (fun _ : Fin 1 => bit) ((0 : Fin 1).natAdd w) = _
    simp
  · change Fin.append a (fun _ : Fin 1 => bit) (j.castAdd 1) = _
    simp

namespace Gates
open NandArithmetic

/-- A true wire from an arbitrary seed: NAND(seed, NAND(seed, seed)). -/
def truth : NCircuit 1 1 :=
  ((NandArithmetic.Circuit.select (fun _ : Fin 1 => (0 : Fin 1))).fanout NandArithmetic.Circuit.not).comp NandArithmetic.Circuit.nand

@[simp] theorem eval_truth (x : Bits 1) (i : Fin 1) : truth.eval x i = true := by
  simp [truth, Fin.append, Fin.addCases]

@[simp] theorem gates_truth : truth.gates = 2 := by simp [truth]

def constant (bit : Bool) : NCircuit 1 1 := if bit then truth else truth.comp NandArithmetic.Circuit.not

@[simp] theorem eval_constant (bit : Bool) (x : Bits 1) (i : Fin 1) :
    (constant bit).eval x i = bit := by cases bit <;> simp [constant]

def constantCost (bit : Bool) : Nat := if bit then 2 else 3

@[simp] theorem gates_constant (bit : Bool) : (constant bit).gates = constantCost bit := by
  cases bit <;> simp [constant, constantCost]

/-- One circuit per output bit; each supplied DAG is appended exactly once. -/
def bundle {n : Nat} : (m : Nat) → (Fin m → NCircuit n 1) → NCircuit n m
  | 0, _ => NandArithmetic.Circuit.select Fin.elim0
  | m + 1, f => (bundle m (fun i => f i.castSucc)).fanout (f (Fin.last m))

@[simp] theorem eval_bundle {n m : Nat} (f : Fin m → NCircuit n 1) (x : Bits n) :
    (bundle m f).eval x = fun i => (f i).eval x 0 := by
  induction m with
  | zero => funext i; exact Fin.elim0 i
  | succ m ih =>
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change ((bundle m (fun j => f j.castSucc)).fanout (f (Fin.last m))).eval x
        ((0 : Fin 1).natAdd m) = _
      simp
    · change ((bundle m (fun j => f j.castSucc)).fanout (f (Fin.last m))).eval x
        (j.castAdd 1) = _
      simp [ih]

theorem gates_bundle {n m : Nat} (f : Fin m → NCircuit n 1) :
    (bundle m f).gates = ∑ i, (f i).gates := by
  induction m with
  | zero => simp [bundle]
  | succ m ih => simp [bundle, ih, Fin.sum_univ_castSucc]

def appendNand {w : Nat} (left right : Fin w) : NCircuit w (w + 1) :=
  (NandArithmetic.Circuit.select id).fanout
    (NandArithmetic.Circuit.nand.relabel (fun i => if i = 0 then left else right))

@[simp] theorem eval_appendNand {w : Nat} (left right : Fin w) (x : Bits w) :
    (appendNand left right).eval x = appendBit x (!(x left && x right)) := by
  simp only [appendNand, NandArithmetic.Circuit.eval_fanout, NandArithmetic.Circuit.eval_select, Function.comp_id]
  have h : (NandArithmetic.Circuit.nand.relabel (fun i => if i = 0 then left else right)).eval x =
      fun _ : Fin 1 => !(x left && x right) := by funext i; simp
  rw [h, append_singleton]

@[simp] theorem gates_appendNand {w : Nat} (left right : Fin w) :
    (appendNand left right).gates = 1 := by simp [appendNand]

/-- Preserve the old wires and mask every new output with the actual enable bit. -/
def mask {w : Nat} (m : Nat) (enable : Fin w) : NCircuit (w + m) (w + m) :=
  (NandArithmetic.Circuit.select (Fin.castAdd m)).fanout (bundle m (fun i =>
    NandArithmetic.Circuit.and.relabel (fun j => if j = 0 then enable.castAdd m else i.natAdd w)))

@[simp] theorem eval_mask {w m : Nat} (enable : Fin w) (a : Bits w) (b : Bits m) :
    (mask m enable).eval (Fin.append a b) =
      Fin.append a (fun i => a enable && b i) := by
  simp [mask, Function.comp_def]

@[simp] theorem gates_mask {w m : Nat} (enable : Fin w) :
    (mask m enable).gates = 2 * m := by
  simp [mask, gates_bundle, Nat.mul_comm]

end Gates

/-- The inlined primitive and its guard, with its raw block explicitly supplied. -/
def site {σ : Signature} (impl : Implementation σ) {w : Nat} (op : σ.Op)
    (args : Fin (σ.inputArity op) → Fin w) (enable : Fin w) :
    NCircuit (w + (impl op).coins) (w + σ.outputArity op) :=
  let body := (impl op).circuit.relabel
    (Fin.append (fun i => (args i).castAdd (impl op).coins) (Fin.natAdd w))
  ((NandArithmetic.Circuit.select (Fin.castAdd (impl op).coins)).fanout body).comp
    (Gates.mask (σ.outputArity op) enable)

def siteRun {σ : Signature} (impl : Implementation σ) {w : Nat} (op : σ.Op)
    (args : Fin (σ.inputArity op) → Fin w) (enable : Fin w)
    (a : Bits w) (tape : Bits (impl op).coins) : Bits (w + σ.outputArity op) :=
  Fin.append a (fun i => a enable && (impl op).run (fun j => a (args j)) tape i)

@[simp] theorem eval_site {σ : Signature} (impl : Implementation σ) {w : Nat} (op : σ.Op)
    (args : Fin (σ.inputArity op) → Fin w) (enable : Fin w)
    (a : Bits w) (tape : Bits (impl op).coins) :
    (site impl op args enable).eval (Fin.append a tape) =
      siteRun impl op args enable a tape := by
  have h : (Fin.append a tape) ∘
      (Fin.append (fun i => (args i).castAdd (impl op).coins) (Fin.natAdd w)) =
      Fin.append (fun i => a (args i)) tape := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  simp [site, h, Primitive.run, siteRun, Function.comp_def]

@[simp] theorem gates_site {σ : Signature} (impl : Implementation σ) {w : Nat} (op : σ.Op)
    (args : Fin (σ.inputArity op) → Fin w) (enable : Fin w) :
    (site impl op args enable).gates = (impl op).circuit.gates + 2 * σ.outputArity op := by
  simp [site]

/-- An unused raw block integrates out exactly; no event or conditional law is added. -/
theorem siteRun_law {σ : Signature} (impl : Implementation σ) {w : Nat} (op : σ.Op)
    (args : Fin (σ.inputArity op) → Fin w) (enable : Fin w) (a : Bits w) :
    (uniform (Bits (impl op).coins)).map (siteRun impl op args enable a) =
      if a enable then ((semantics impl) op (fun i => a (args i))).map (Fin.append a)
      else FiniteRealLaw.pure (Fin.append a (fun _ => false)) := by
  apply eq_of_expect_eq
  intro test
  cases h : a enable <;>
    simp [h, siteRun, semantics, Primitive.law, expect_map, expect_pure, expect_const]

end NuSeal.ClassicalOracleBackend
