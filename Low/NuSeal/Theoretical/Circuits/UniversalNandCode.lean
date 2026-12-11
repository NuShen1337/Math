import Theoretical.Compiler.CompilerCircuit
import MathlibImports

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-!
# Explicit bounded NAND code and its polynomial one-hot serialization

A capacity specifies the number of input and NAND-gate slots. Wire indices are
serialized in unary one-hot form. This is intentionally a concrete representation
class; no assertion identifies an unspecified obfuscator output with this code.
-/
namespace NuSeal.UniversalNand
open Compiler

/-- Every gate refers only to inputs and strictly earlier gate slots. -/
structure Code (inputs gates : Nat) where
  gate : (j : Fin gates) → Fin (inputs + j.val) × Fin (inputs + j.val)
  output : Fin (inputs + gates)

def Code.prefix {n t : Nat} (c : Code n (t + 1)) : Code n t where
  gate j := c.gate j.castSucc
  output := (c.gate (Fin.last t)).1

/-- Construct the actual finite DAG, rather than postulating evaluator semantics. -/
def Code.program {n : Nat} : {t : Nat} → Code n t → NandProgram n (n + t)
  | 0, _ => .inputs n
  | t + 1, c => .step c.prefix.program (c.gate (Fin.last t)).1 (c.gate (Fin.last t)).2

def Code.eval {n t : Nat} (c : Code n t) (x : Fin n → Bool) : Bool :=
  c.program.eval x c.output

@[simp] theorem Code.program_gates {n t : Nat} (c : Code n t) : c.program.gates = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [program, NandProgram.gates, ih]

/-- Total wire capacity and fixed descriptor length. -/
def wireCount (n t : Nat) := n + t
def descriptionBits (n t : Nat) := t * wireCount n t + (t * wireCount n t + wireCount n t)

structure Descriptor (n t : Nat) where
  left : Fin t → Fin (wireCount n t) → Bool
  right : Fin t → Fin (wireCount n t) → Bool
  output : Fin (wireCount n t) → Bool

def leftSlot {n t : Nat} (j : Fin t) (i : Fin (wireCount n t)) :
    Fin (descriptionBits n t) :=
  (finProdFinEquiv (j, i)).castAdd (t * wireCount n t + wireCount n t)

def rightSlot {n t : Nat} (j : Fin t) (i : Fin (wireCount n t)) :
    Fin (descriptionBits n t) :=
  ((finProdFinEquiv (j, i)).castAdd (wireCount n t)).natAdd (t * wireCount n t)

def outputSlot {n t : Nat} (i : Fin (wireCount n t)) : Fin (descriptionBits n t) :=
  (i.natAdd (t * wireCount n t)).natAdd (t * wireCount n t)

def Descriptor.bits {n t : Nat} (d : Descriptor n t) : Fin (descriptionBits n t) → Bool :=
  Fin.append (fun i => d.left (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
    (Fin.append (fun i => d.right (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) d.output)

@[simp] theorem Descriptor.bits_left {n t : Nat} (d : Descriptor n t)
    (j : Fin t) (i : Fin (wireCount n t)) : d.bits (leftSlot j i) = d.left j i := by
  simp only [bits, leftSlot, Fin.append_left, Equiv.symm_apply_apply]

@[simp] theorem Descriptor.bits_right {n t : Nat} (d : Descriptor n t)
    (j : Fin t) (i : Fin (wireCount n t)) : d.bits (rightSlot j i) = d.right j i := by
  simp only [bits, rightSlot, Fin.append_right, Fin.append_left, Equiv.symm_apply_apply]

@[simp] theorem Descriptor.bits_output {n t : Nat} (d : Descriptor n t)
    (i : Fin (wireCount n t)) : d.bits (outputSlot i) = d.output i := by
  simp [bits, outputSlot, Fin.append]

def Descriptor.ofBits {n t : Nat} (bits : Fin (descriptionBits n t) → Bool) : Descriptor n t :=
  ⟨fun j i => bits (leftSlot j i), fun j i => bits (rightSlot j i), fun i => bits (outputSlot i)⟩

@[simp] theorem Descriptor.ofBits_bits {n t : Nat} (d : Descriptor n t) : ofBits d.bits = d := by
  cases d
  simp [ofBits]

def oneHot {w : Nat} (j : Fin w) : Fin w → Bool := fun i => decide (i = j)

def Code.serialize {n t : Nat} (c : Code n t) : Descriptor n t where
  left j := oneHot ⟨(c.gate j).1.val, by have := (c.gate j).1.isLt; have := j.isLt; unfold wireCount; omega⟩
  right j := oneHot ⟨(c.gate j).2.val, by have := (c.gate j).2.isLt; have := j.isLt; unfold wireCount; omega⟩
  output := oneHot c.output

/-- The serialization is quadratic in the gate/input capacity. -/
theorem descriptionBits_polynomial (n t : Nat) :
    descriptionBits n t = (2 * t + 1) * (n + t) := by
  unfold descriptionBits wireCount
  ring

/-- Boolean fixed-width multiplexer. It does not branch on a decoded index. -/
def select {w : Nat} (bits values : Fin w → Bool) : Bool :=
  (List.finRange w).any (fun i => bits i && values i)

/-- A selector is valid precisely when it is an earlier-wire one-hot index.
Enumeration is over the w possible wire indices, not over 2^w bitstrings. -/
def selectorValid {w : Nat} (bits : Fin w → Bool) (limit : Nat) : Bool :=
  (List.finRange w).any (fun j => decide (j.val < limit) &&
    (List.finRange w).all (fun i => bits i == oneHot j i))

theorem selectorValid_iff {w : Nat} (bits : Fin w → Bool) (limit : Nat) :
    selectorValid bits limit = true ↔ ∃ j : Fin w, j.val < limit ∧ bits = oneHot j := by
  simp only [selectorValid, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, beq_iff_eq]
  simp only [List.mem_finRange, true_and, forall_true_left]
  constructor
  · rintro ⟨j, hj, he⟩
    exact ⟨j, hj, funext he⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, fun _ => rfl⟩

@[simp] theorem select_oneHot {w : Nat} (j : Fin w) (values : Fin w → Bool) :
    select (oneHot j) values = values j := by
  apply Bool.eq_iff_iff.mpr
  simp [select, oneHot]

@[simp] theorem selectorValid_oneHot {w : Nat} (j : Fin w) (limit : Nat) :
    selectorValid (oneHot j) limit = decide (j.val < limit) := by
  apply Bool.eq_iff_iff.mpr
  rw [selectorValid_iff]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk, he⟩
    have h := congrFun he j
    simp [oneHot] at h
    subst k
    exact hk
  · intro hj
    exact ⟨j, hj, rfl⟩

/-- Canonical embedding of a prefix wire into the fixed-capacity array. -/
def prefixWire {n t s : Nat} (h : s ≤ t) (i : Fin (n + s)) : Fin (wireCount n t) :=
  ⟨i.val, by have := i.isLt; unfold wireCount; omega⟩

def gateWire {n t : Nat} (j : Fin t) : Fin (wireCount n t) :=
  ⟨n + j.val, by have := j.isLt; unfold wireCount; omega⟩

def initial {n t : Nat} (x : Fin n → Bool) (i : Fin (wireCount n t)) : Bool :=
  if h : i.val < n then x ⟨i.val, h⟩ else false

/-- Every update is at a public, predetermined slot. Selectors remain data. -/
def runPrefix {n t : Nat} (d : Descriptor n t) (x : Fin n → Bool) :
    (s : Nat) → s ≤ t → Fin (wireCount n t) → Bool
  | 0, _ => initial x
  | s + 1, h =>
    let old := runPrefix d x s (by omega)
    let j : Fin t := ⟨s, by omega⟩
    Function.update old (gateWire j) (!(select (d.left j) old && select (d.right j) old))

def Descriptor.valid {n t : Nat} (d : Descriptor n t) : Bool :=
  (List.finRange t).all (fun j => selectorValid (d.left j) (n + j.val) &&
    selectorValid (d.right j) (n + j.val)) && selectorValid d.output (wireCount n t)

/-- Total evaluator: malformed indices, non-one-hot selectors and forward
references reject. No descriptor bit controls the topology of runPrefix. -/
def Descriptor.eval {n t : Nat} (d : Descriptor n t) (x : Fin n → Bool) : Bool :=
  d.valid && select d.output (runPrefix d x t (Nat.le_refl t))

def prefixProgram {n : Nat} : (s : Nat) →
    ((j : Fin s) → Fin (n + j.val) × Fin (n + j.val)) → NandProgram n (n + s)
  | 0, _ => .inputs n
  | s + 1, gate => .step (prefixProgram s (fun j => gate j.castSucc))
    (gate (Fin.last s)).1 (gate (Fin.last s)).2

theorem Code.program_eq_prefixProgram {n t : Nat} (c : Code n t) :
    c.program = prefixProgram t c.gate := by
  induction t with
  | zero => rfl
  | succ t ih => simp [program, prefixProgram, ih, Code.prefix]

/-- Pointwise simulation invariant for every bounded execution prefix. -/
theorem runPrefix_serialize {n t : Nat} (c : Code n t) (x : Fin n → Bool)
    (s : Nat) (h : s ≤ t) (i : Fin (n + s)) :
    runPrefix c.serialize x s h (prefixWire h i) =
      (prefixProgram s (fun j => c.gate ⟨j.val, by have := j.isLt; omega⟩)).eval x i := by
  induction s with
  | zero => simp [runPrefix, initial, prefixWire, prefixProgram, NandProgram.eval]
  | succ s ih =>
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp only [runPrefix, prefixProgram, NandProgram.eval, Fin.lastCases_last,
        Code.serialize, select_oneHot]
      simp only [prefixWire, gateWire, Fin.val_last, Function.update]
      split_ifs with hidx
      · congr 2
        · exact ih (by omega) ((c.gate ⟨s, by omega⟩).1)
        · exact ih (by omega) ((c.gate ⟨s, by omega⟩).2)
      · exact False.elim (hidx (by apply Fin.ext; rfl))
    · have hne : prefixWire h k.castSucc ≠ gateWire (⟨s, by omega⟩ : Fin t) := by
        intro he
        have he' := congrArg Fin.val he
        have := k.isLt
        simp [prefixWire, gateWire] at he'
        omega
      simp only [runPrefix, prefixProgram, NandProgram.eval, Fin.lastCases_castSucc]
      rw [Function.update_of_ne hne]
      exact ih (by omega) k

@[simp] theorem Code.serialize_valid {n t : Nat} (c : Code n t) : c.serialize.valid = true := by
  simp only [Descriptor.valid, Code.serialize, selectorValid_oneHot, List.all_eq_true,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro j _
    exact ⟨(c.gate j).1.isLt, (c.gate j).2.isLt⟩
  · exact c.output.isLt

/-- Exact semantic theorem for the concrete serialized finite-DAG code class. -/
theorem Code.serialize_eval {n t : Nat} (c : Code n t) (x : Fin n → Bool) :
    c.serialize.eval x = c.eval x := by
  rw [Descriptor.eval, serialize_valid, Bool.true_and]
  change select (oneHot c.output) _ = _
  rw [select_oneHot, Code.eval, program_eq_prefixProgram]
  exact runPrefix_serialize c x t (Nat.le_refl t) c.output

/-- All invalid selectors reject, regardless of secret inputs. -/
theorem Descriptor.reject_invalid {n t : Nat} (d : Descriptor n t) (x : Fin n → Bool)
    (h : d.valid = false) : d.eval x = false := by
  simp [eval, h]

end NuSeal.UniversalNand
