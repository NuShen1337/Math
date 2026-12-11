import Theoretical.Primitives.GarblingAlgorithms
import Theoretical.Source.SourceCircuitChecks

/-!
# Concrete NAND implementation of the garbling verifier

Receiver first messages and evaluated functions are finite multi-output NAND
DAGs with public gate bounds. Every fixed-width raw word is parsed as labels.
The two constant wires are appended by the execution interface, once; they are
not adversarial input bits. All dimensions, including zero, are supported.
-/
set_option maxHeartbeats 2000000
namespace NuSeal.GarblingCircuit
open NandArithmetic Garbling
open scoped BigOperators

abbrev Bits (n : Nat) := Fin n → Bool
abbrev Bounded (n o cap : Nat) := {c : Circuit n o // c.gates ≤ cap}
abbrev Raw (a r : Nat) := Bits (a * (1 + r))

def slot {a r : Nat} (i : Fin a) (j : Fin (1 + r)) : Fin (a * (1 + r)) :=
  finProdFinEquiv (i, j)

def labels {a r : Nat} (raw : Raw a r) : Labels a (Bits r) :=
  fun i => (raw (slot i ((0 : Fin 1).castAdd r)), fun j => raw (slot i (j.natAdd 1)))

def encodeLabels {a r : Nat} (ls : Labels a (Bits r)) : Raw a r :=
  fun p => Fin.append (fun _ : Fin 1 => (ls (finProdFinEquiv.symm p).1).1)
    (ls (finProdFinEquiv.symm p).1).2 (finProdFinEquiv.symm p).2

def parse {a r : Nat} (raw : Raw a r) : Option (Labels a (Bits r)) := some (labels raw)

@[simp] theorem labels_encode {a r : Nat} (ls : Labels a (Bits r)) :
    labels (encodeLabels ls) = ls := by
  funext i
  apply Prod.ext
  · simp [labels, encodeLabels, slot]
  · funext j
    simp [labels, encodeLabels, slot]

@[simp] theorem encode_labels {a r : Nat} (raw : Raw a r) :
    encodeLabels (labels raw) = raw := by
  funext p
  obtain ⟨⟨i,j⟩, rfl⟩ := finProdFinEquiv.surjective p
  refine Fin.addCases (fun z => ?_) (fun t => ?_) j
  · have hz : z = 0 := Subsingleton.elim _ _
    subst z
    simp [encodeLabels, labels, slot]
  · simp [encodeLabels, labels, slot]

@[simp] theorem parse_encode {a r : Nat} (ls : Labels a (Bits r)) :
    parse (encodeLabels ls) = some ls := by simp [parse]

/-- Choice followed by the receiver's exact tape, with no opaque semantic primitive. -/
def first {r k fg : Nat} (f : Bounded (1 + r) k fg) (b : Bool) (t : Bits r) : Bits k :=
  f.val.eval (Fin.append (fun _ : Fin 1 => b) t)

def evaluate {a o cg : Nat} (c : Bounded a o cg) : Bits a → Bits o := c.val.eval

def pinned {n : Nat} (x : Bits n) : Bits (n + 2) :=
  Fin.append x (fun j : Fin 2 => j.val == 1)

def pin {n : Nat} (b : Bool) : Fin (n + 2) :=
  (if b then (1 : Fin 2) else 0).natAdd n

@[simp] theorem pinned_pin {n : Nat} (x : Bits n) (b : Bool) : pinned x (pin b) = b := by
  cases b <;> simp [pinned, pin]

@[simp] theorem pinned_raw {n : Nat} (x : Bits n) (i : Fin n) :
    pinned x (i.castAdd 2) = x i := by simp [pinned]

def constant {n o : Nat} (value : Bits o) : Circuit (n + 2) o :=
  Circuit.select (fun i => pin (value i))

@[simp] theorem constant_eval {n o : Nat} (value : Bits o) (x : Bits n) :
    (constant value).eval (pinned x) = value := by funext i; simp [constant]

@[simp] theorem constant_gates {n o : Nat} (value : Bits o) :
    (constant (n := n) value).gates = 0 := rfl

def equalBit {n : Nat} (p q : Circuit n 1) : Circuit n 1 :=
  ((p.fanout q).comp Circuit.xor).comp Circuit.not

@[simp] theorem equalBit_eval {n : Nat} (p q : Circuit n 1) (x : Bits n) :
    (equalBit p q).eval x 0 = true ↔ p.eval x 0 = q.eval x 0 := by
  simp only [equalBit, Circuit.eval_comp, Circuit.eval_not, Circuit.eval_xor,
    Circuit.eval_fanout]
  change (!(p.eval x 0 ^^ q.eval x 0)) = true ↔ _
  cases p.eval x 0 <;> cases q.eval x 0 <;> decide

@[simp] theorem equalBit_gates {n : Nat} (p q : Circuit n 1) :
    (equalBit p q).gates = p.gates + q.gates + 5 := by simp [equalBit]

def chooseBit {n : Nat} (s p q : Circuit n 1) : Circuit n 1 :=
  (s.fanout (p.fanout q)).comp Circuit.mux

@[simp] theorem chooseBit_eval {n : Nat} (s p q : Circuit n 1) (x : Bits n) :
    (chooseBit s p q).eval x 0 = if s.eval x 0 then p.eval x 0 else q.eval x 0 := by
  simp [chooseBit, Fin.append, Fin.addCases]

@[simp] theorem chooseBit_gates {n : Nat} (s p q : Circuit n 1) :
    (chooseBit s p q).gates = s.gates + p.gates + q.gates + 8 := by simp [chooseBit]; omega

def tagCircuit {a r : Nat} (i : Fin a) : Circuit (a * (1+r) + 2) 1 :=
  Circuit.select (fun _ => (slot i ((0 : Fin 1).castAdd r)).castAdd 2)

@[simp] theorem tagCircuit_eval {a r : Nat} (i : Fin a) (x : Raw a r) :
    (tagCircuit i).eval (pinned x) 0 = (labels x i).1 := by simp [tagCircuit, labels]

@[simp] theorem tagCircuit_gates {a r : Nat} (i : Fin a) :
    (tagCircuit (r := r) i).gates = 0 := rfl

def bitCircuit {a r : Nat} (mask : Bits a) (i : Fin a) : Circuit (a * (1+r) + 2) 1 :=
  if mask i then (tagCircuit i).comp Circuit.not else tagCircuit i

@[simp] theorem bitCircuit_eval {a r : Nat} (mask : Bits a) (i : Fin a) (x : Raw a r) :
    (bitCircuit mask i).eval (pinned x) 0 = labelBits mask (labels x) i := by
  cases hm : mask i <;> simp [bitCircuit, hm, labelBits]

theorem bitCircuit_gates_le {a r : Nat} (mask : Bits a) (i : Fin a) :
    (bitCircuit (r := r) mask i).gates ≤ 1 := by
  unfold bitCircuit
  split <;> simp

def bitsCircuit {a r : Nat} (mask : Bits a) : Circuit (a * (1+r) + 2) a :=
  Circuit.bundle (bitCircuit mask)

@[simp] theorem bitsCircuit_eval {a r : Nat} (mask : Bits a) (x : Raw a r) :
    (bitsCircuit mask).eval (pinned x) = labelBits mask (labels x) := by
  funext i
  simp [bitsCircuit]

theorem bitsCircuit_gates_le {a r : Nat} (mask : Bits a) :
    (bitsCircuit (r := r) mask).gates ≤ a := by
  rw [bitsCircuit, Circuit.gates_bundle]
  calc
    _ ≤ ∑ _ : Fin a, 1 := Finset.sum_le_sum fun i _ => bitCircuit_gates_le mask i
    _ = a := by simp

def firstCircuit {a r k fg : Nat} (f : Bounded (1+r) k fg) (i : Fin a) :
    Circuit (a*(1+r)+2) k :=
  f.val.relabel (Fin.addCases (fun _ : Fin 1 => pin false)
    (fun j : Fin r => (slot i (j.natAdd 1)).castAdd 2))

@[simp] theorem firstCircuit_eval {a r k fg : Nat} (f : Bounded (1+r) k fg)
    (i : Fin a) (x : Raw a r) :
    (firstCircuit f i).eval (pinned x) = first f false (labels x i).2 := by
  rw [firstCircuit, Circuit.eval_relabel, first]
  apply congrArg f.val.eval
  funext j
  refine Fin.addCases (fun z => ?_) (fun t => ?_) j <;>
    simp [labels, pinned, pin]

theorem firstCircuit_gates_le {a r k fg : Nat} (f : Bounded (1+r) k fg) (i : Fin a) :
    (firstCircuit f i).gates ≤ fg := by simpa [firstCircuit] using f.property

end NuSeal.GarblingCircuit
