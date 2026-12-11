import Theoretical.Source.SourcePaddingCircuit

/-!
# Data-controlled templates for literal NAND syntax

A template is a finite compositional description of circuits. Its decisions
are themselves fixed NAND circuits on ordinary descriptor bits. Interpreting
it preserves the original graph, not just the graph's Boolean function.
The measures below charge both sides of every decision. They are structural
measures, not a theorem about the execution time of a serializer.
-/
namespace NuSeal.SourceProgramSerialization
open NandArithmetic
open scoped BigOperators

/-- Only fixed graph leaves and fixed NAND tests may inspect descriptor data. -/
inductive Template (data : Nat) : Nat → Nat → Type
  | fixed {n k : Nat} (c : Circuit n k) : Template data n k
  | choose {n k : Nat} (test : Circuit data 1)
      (yes no : Template data n k) : Template data n k
  | comp {n k r : Nat} (a : Template data n k) (b : Template data k r) :
      Template data n r
  | fanout {n k r : Nat} (a : Template data n k) (b : Template data n r) :
      Template data n (k + r)
  | relabel {n k r : Nat} (a : Template data n k) (f : Fin n → Fin r) :
      Template data r k
  | mapOutput {n k r : Nat} (a : Template data n k) (f : Fin r → Fin k) :
      Template data n r

namespace Template

/-- An interpretation into actual circuit syntax, including all original gates. -/
def evalTemplate {data : Nat} (x : Fin data → Bool) :
    {n k : Nat} → Template data n k → Circuit n k
  | _, _, .fixed c => c
  | _, _, .choose test yes no =>
      if test.eval x 0 then evalTemplate x yes else evalTemplate x no
  | _, _, .comp a b => (evalTemplate x a).comp (evalTemplate x b)
  | _, _, .fanout a b => (evalTemplate x a).fanout (evalTemplate x b)
  | _, _, .relabel a f => (evalTemplate x a).relabel f
  | _, _, .mapOutput a f => (evalTemplate x a).mapOutput f

/-- Enough slots for any interpreted graph; both decision alternatives count. -/
def capacity {data : Nat} : {n k : Nat} → Template data n k → Nat
  | _, _, .fixed c => c.gates
  | _, _, .choose _ yes no => capacity yes + capacity no
  | _, _, .comp a b => capacity a + capacity b
  | _, _, .fanout a b => capacity a + capacity b
  | _, _, .relabel a _ => capacity a
  | _, _, .mapOutput a _ => capacity a

/-- Structural size also charges test gates, arities, and every syntax node. -/
def size {data : Nat} : {n k : Nat} → Template data n k → Nat
  | n, k, .fixed c => 1 + n + k + c.gates
  | n, k, .choose test yes no => 1 + data + n + k + test.gates + size yes + size no
  | n, r, .comp a b => 1 + n + r + size a + size b
  | n, _, .fanout a b => 1 + n + size a + size b
  | r, k, .relabel a _ => 1 + r + k + size a
  | n, r, .mapOutput a _ => 1 + n + r + size a

theorem evalTemplate_gates_le {data n k : Nat} (t : Template data n k)
    (x : Fin data → Bool) : (t.evalTemplate x).gates ≤ t.capacity := by
  induction t with
  | fixed c => exact le_refl _
  | choose test yes no iy ino =>
      simp only [evalTemplate, capacity]
      split <;> omega
  | comp a b ia ib => simpa only [evalTemplate, capacity, Circuit.gates_comp]
      using Nat.add_le_add ia ib
  | fanout a b ia ib => simpa only [evalTemplate, capacity, Circuit.gates_fanout]
      using Nat.add_le_add ia ib
  | relabel a f ia => simpa only [evalTemplate, capacity, Circuit.gates_relabel] using ia
  | mapOutput a f ia => simpa only [evalTemplate, capacity, Circuit.gates_mapOutput] using ia

theorem capacity_le_size {data n k : Nat} (t : Template data n k) :
    t.capacity ≤ t.size := by
  induction t <;> simp only [capacity, size] <;> omega

/-- A descriptor input is a zero-gate, fixed NAND-circuit test. -/
def bit {data n k : Nat} (i : Fin data) (yes no : Template data n k) :
    Template data n k := choose (Circuit.select (fun _ => i)) yes no

@[simp] theorem evalTemplate_bit {data n k : Nat} (x : Fin data → Bool)
    (i : Fin data) (yes no : Template data n k) :
    (bit i yes no).evalTemplate x =
      if x i then yes.evalTemplate x else no.evalTemplate x := rfl

/-- Literal lift of the existing chronological bundle constructor. -/
def bundle {data n : Nat} : {k : Nat} → (Fin k → Template data n 1) → Template data n k
  | 0, _ => fixed (Circuit.select Fin.elim0)
  | k + 1, cs => (bundle (fun i => cs i.castSucc)).fanout (cs (Fin.last k))

@[simp] theorem evalTemplate_bundle {data n k : Nat} (x : Fin data → Bool)
    (cs : Fin k → Template data n 1) :
    (bundle cs).evalTemplate x = Circuit.bundle (fun i => (cs i).evalTemplate x) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [bundle, evalTemplate, Circuit.bundle, ih]

@[simp] theorem capacity_bundle {data n k : Nat} (cs : Fin k → Template data n 1) :
    (bundle cs).capacity = ∑ i, (cs i).capacity := by
  induction k with
  | zero => simp [bundle, capacity]
  | succ k ih => simp only [bundle, capacity, ih, Fin.sum_univ_castSucc]

/-- Literal lift of the source conjunction, preserving the seed and gate order. -/
def all {data n : Nat} (one : Fin n) :
    {k : Nat} → (Fin k → Template data n 1) → Template data n 1
  | 0, _ => fixed (Circuit.select (fun _ => one))
  | k + 1, cs => ((all one (fun i => cs i.castSucc)).fanout
      (cs (Fin.last k))).comp (fixed Circuit.and)

@[simp] theorem evalTemplate_all {data n k : Nat} (x : Fin data → Bool)
    (one : Fin n) (cs : Fin k → Template data n 1) :
    (all one cs).evalTemplate x = Circuit.all one (fun i => (cs i).evalTemplate x) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [all, evalTemplate, Circuit.all, ih]

@[simp] theorem capacity_all {data n k : Nat} (one : Fin n)
    (cs : Fin k → Template data n 1) :
    (all one cs).capacity = (∑ i, (cs i).capacity) + 2 * k := by
  induction k with
  | zero => simp [all, capacity]
  | succ k ih => simp [all, capacity, ih, Fin.sum_univ_castSucc]; omega

/-- Literal lift of fixed-width addition, including its generated zero carry. -/
def addWords {data n w : Nat} (one : Fin n) (a b : Template data n w) :
    Template data n w :=
  (a.fanout (b.fanout (fixed (Circuit.not.relabel (fun _ => one))))).comp
    (fixed ((Circuit.adder w).mapOutput Fin.castSucc))

@[simp] theorem evalTemplate_addWords {data n w : Nat} (x : Fin data → Bool)
    (one : Fin n) (a b : Template data n w) :
    (addWords one a b).evalTemplate x =
      Circuit.addWords one (a.evalTemplate x) (b.evalTemplate x) := rfl

@[simp] theorem capacity_addWords {data n w : Nat} (one : Fin n)
    (a b : Template data n w) :
    (addWords one a b).capacity = a.capacity + b.capacity + 1 + 19 * w := by
  simp [addWords, capacity]; omega

/-- Literal lift of the serial accumulator; no matrix assignment is enumerated. -/
def sumWords {data n w : Nat} (one : Fin n) :
    {k : Nat} → (Fin k → Template data n w) → Template data n w
  | 0, _ => fixed (Circuit.constWord one w 0)
  | k + 1, cs => addWords one (sumWords one (fun i => cs i.castSucc)) (cs (Fin.last k))

@[simp] theorem evalTemplate_sumWords {data n w k : Nat} (x : Fin data → Bool)
    (one : Fin n) (cs : Fin k → Template data n w) :
    (sumWords one cs).evalTemplate x =
      Circuit.sumWords one (fun i => (cs i).evalTemplate x) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumWords, evalTemplate_addWords, Circuit.sumWords, ih]

@[simp] theorem capacity_sumWords {data n w k : Nat} (one : Fin n)
    (cs : Fin k → Template data n w) :
    (sumWords one cs).capacity = (∑ i, (cs i).capacity) + 1 + k * (1 + 19 * w) := by
  induction k with
  | zero => simp [sumWords, capacity]
  | succ k ih => simp only [sumWords, capacity_addWords, ih, Fin.sum_univ_castSucc]; ring

def checkLE {data n w : Nat} (one : Fin n) (a b : Template data n w) :
    Template data n 1 :=
  (a.fanout (b.fanout (fixed (Circuit.select (fun _ : Fin 1 => one))))).comp
    (fixed (Circuit.compareLE w))

@[simp] theorem evalTemplate_checkLE {data n w : Nat} (x : Fin data → Bool)
    (one : Fin n) (a b : Template data n w) :
    (checkLE one a b).evalTemplate x =
      Circuit.checkLE one (a.evalTemplate x) (b.evalTemplate x) := rfl

@[simp] theorem capacity_checkLE {data n w : Nat} (one : Fin n)
    (a b : Template data n w) :
    (checkLE one a b).capacity = a.capacity + b.capacity + 20 * w := by
  simp [checkLE, capacity]

def checkEQ {data n w : Nat} (one : Fin n) (a b : Template data n w) :
    Template data n 1 :=
  ((checkLE one a b).fanout (checkLE one b a)).comp (fixed Circuit.and)

@[simp] theorem evalTemplate_checkEQ {data n w : Nat} (x : Fin data → Bool)
    (one : Fin n) (a b : Template data n w) :
    (checkEQ one a b).evalTemplate x =
      Circuit.checkEQ one (a.evalTemplate x) (b.evalTemplate x) := rfl

@[simp] theorem capacity_checkEQ {data n w : Nat} (one : Fin n)
    (a b : Template data n w) :
    (checkEQ one a b).capacity = 2 * (a.capacity + b.capacity) + 40 * w + 2 := by
  simp [checkEQ, capacity]; omega

/-- Literal parity fold with a separately controlled, zero-gate seed. -/
def parity {data n : Nat} (seed : Template data n 1) :
    {k : Nat} → (Fin k → Template data n 1) → Template data n 1
  | 0, _ => seed
  | k + 1, cs => ((parity seed (fun i => cs i.castSucc)).fanout
      (cs (Fin.last k))).comp (fixed Circuit.xor)

@[simp] theorem evalTemplate_parity {data n k : Nat} (x : Fin data → Bool)
    (seed : Template data n 1) (s : Fin n)
    (hs : seed.evalTemplate x = Circuit.select (fun _ => s))
    (cs : Fin k → Template data n 1) :
    (parity seed cs).evalTemplate x =
      SourcePaddingCircuit.parityCircuit s (fun i => (cs i).evalTemplate x) := by
  induction k with
  | zero => exact hs
  | succ k ih => simp only [parity, evalTemplate, SourcePaddingCircuit.parityCircuit, ih]

@[simp] theorem capacity_parity {data n k : Nat} (seed : Template data n 1)
    (cs : Fin k → Template data n 1) :
    (parity seed cs).capacity = seed.capacity + (∑ i, (cs i).capacity) + 4 * k := by
  induction k with
  | zero => simp [parity]
  | succ k ih => simp [parity, capacity, ih, Fin.sum_univ_castSucc]; omega

/-- A linear chain of public alternatives, never a table over descriptor words. -/
def casesByIndex {data n k : Nat} (fallback : Template data n k) :
    {q : Nat} → (Fin q → Circuit data 1) →
      (Fin q → Template data n k) → Template data n k
  | 0, _, _ => fallback
  | q + 1, tests, branches => choose (tests (Fin.last q)) (branches (Fin.last q))
      (casesByIndex fallback (fun i => tests i.castSucc) (fun i => branches i.castSucc))

theorem evalTemplate_casesByIndex {data n k q : Nat} (x : Fin data → Bool)
    (fallback : Template data n k) (tests : Fin q → Circuit data 1)
    (branches : Fin q → Template data n k) (selected : Fin q)
    (ht : ∀ i, (tests i).eval x 0 = decide (i = selected)) :
    (casesByIndex fallback tests branches).evalTemplate x =
      (branches selected).evalTemplate x := by
  induction q with
  | zero => exact Fin.elim0 selected
  | succ q ih =>
      refine Fin.lastCases ?_ (fun j => ?_) selected ht
      · intro ht
        simp [casesByIndex, evalTemplate, ht]
      · intro ht
        have hn : (Fin.last q : Fin (q+1)) ≠ j.castSucc := by
          intro h
          have := congrArg Fin.val h
          simp only [Fin.val_last, Fin.val_castSucc] at this
          omega
        simp only [casesByIndex, evalTemplate, ht, hn, decide_false, Bool.false_eq_true,
          ↓reduceIte]
        apply ih
        intro i
        simp [ht, Fin.castSucc_inj]

@[simp] theorem capacity_casesByIndex {data n k q : Nat}
    (fallback : Template data n k) (tests : Fin q → Circuit data 1)
    (branches : Fin q → Template data n k) :
    (casesByIndex fallback tests branches).capacity =
      fallback.capacity + ∑ i, (branches i).capacity := by
  induction q with
  | zero => simp [casesByIndex]
  | succ q ih => simp [casesByIndex, capacity, ih, Fin.sum_univ_castSucc]; omega

/-- Input and output coordinates, including large zero-gate selectors, are charged. -/
theorem arities_le_size {data n k : Nat} (t : Template data n k) : n+k ≤ t.size := by
  induction t <;> simp only [size] <;> omega

@[simp] theorem size_bundle {data n k : Nat} (cs : Fin k → Template data n 1) :
    (bundle cs).size = n+1 + (∑ i, (cs i).size) + k*(n+1) := by
  induction k with
  | zero => simp [bundle, size]; omega
  | succ k ih => simp [bundle, size, ih, Fin.sum_univ_castSucc]; ring

@[simp] theorem size_all {data n k : Nat} (one : Fin n) (cs : Fin k → Template data n 1) :
    (all one cs).size = n+2 + (∑ i, (cs i).size) + k*(2*n+9) := by
  induction k with
  | zero => simp [all, size]; omega
  | succ k ih => simp [all, size, ih, Fin.sum_univ_castSucc]; ring

@[simp] theorem size_addWords {data n w : Nat} (one : Fin n) (a b : Template data n w) :
    (addWords one a b).size = a.size+b.size+4*n+23*w+8 := by
  simp [addWords, size]; omega

@[simp] theorem size_sumWords {data n w k : Nat} (one : Fin n)
    (cs : Fin k → Template data n w) :
    (sumWords one cs).size = n+w+2 + (∑ i, (cs i).size) + k*(4*n+23*w+8) := by
  induction k with
  | zero => simp [sumWords, size]; omega
  | succ k ih => simp only [sumWords, size_addWords, ih, Fin.sum_univ_castSucc]; ring

@[simp] theorem size_checkLE {data n w : Nat} (one : Fin n) (a b : Template data n w) :
    (checkLE one a b).size = a.size+b.size+4*n+22*w+9 := by
  simp [checkLE, size]; omega

@[simp] theorem size_checkEQ {data n w : Nat} (one : Fin n) (a b : Template data n w) :
    (checkEQ one a b).size = 2*(a.size+b.size)+10*n+44*w+27 := by
  simp [checkEQ, size]; omega

@[simp] theorem size_parity {data n k : Nat} (seed : Template data n 1)
    (cs : Fin k → Template data n 1) :
    (parity seed cs).size = seed.size + (∑ i, (cs i).size) + k*(2*n+11) := by
  induction k with
  | zero => simp [parity]
  | succ k ih => simp [parity, size, ih, Fin.sum_univ_castSucc]; ring

@[simp] theorem size_casesByIndex {data n k q : Nat}
    (fallback : Template data n k) (tests : Fin q → Circuit data 1)
    (branches : Fin q → Template data n k) :
    (casesByIndex fallback tests branches).size = fallback.size +
      (∑ i, (branches i).size) + (∑ i, (tests i).gates) + q*(1+data+n+k) := by
  induction q with
  | zero => simp [casesByIndex]
  | succ q ih => simp [casesByIndex, size, ih, Fin.sum_univ_castSucc]; ring

end Template
end NuSeal.SourceProgramSerialization
