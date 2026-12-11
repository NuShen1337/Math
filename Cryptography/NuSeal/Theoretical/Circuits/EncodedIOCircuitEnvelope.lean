import Theoretical.Source.EncodedSourceIOPins

set_option backward.isDefEq.respectTransparency false

/-! Ordinary fixed-envelope NAND syntax for the native iO algorithm. Existing
inputs are embedded by a proved wire injection and dead gates fill the remaining
public capacity. Every input word of the larger native domain is accounted for.
The fit inequalities are explicit representation budgets, never security facts. -/
noncomputable section
namespace NuSeal.EncodedIOCircuitEnvelope
open Compiler NandArithmetic UniversalNand EncodedSourceIOPins

/-- Ignore precisely the unused native input coordinates. -/
def restrictInput {n targetN : Nat} (hN : n ≤ targetN) (x : Fin targetN → Bool) : Fin n → Bool :=
  x ∘ Fin.castLE hN

def extendInput {n targetN : Nat} (_hN : n ≤ targetN) (x : Fin n → Bool) : Fin targetN → Bool :=
  fun i => if h : i.val < n then x ⟨i.val,h⟩ else false

@[simp] theorem restrict_extend {n targetN : Nat} (hN : n ≤ targetN) (x : Fin n → Bool) :
    restrictInput hN (extendInput hN x) = x := by
  funext i
  simp [restrictInput, extendInput, i.isLt]

def embeddedCircuit {n t targetN : Nat} (hN : n ≤ targetN) (code : Code n t) : Circuit targetN 1 :=
  (codeCircuit code).relabel (Fin.castLE hN)

@[simp] theorem embeddedCircuit_gates {n t targetN : Nat} (hN : n ≤ targetN) (code : Code n t) :
    (embeddedCircuit hN code).gates = t := by simp [embeddedCircuit]

/-- The exact code padded to native capacity, rather than an asserted compatible law. -/
def embedCode {n t targetN targetT : Nat} (hN : n ≤ targetN) (hT : t ≤ targetT)
    (code : Code n t) : Code targetN targetT :=
  SourceCircuitCompiler.castCode (Nat.add_sub_of_le
    (show (embeddedCircuit hN code).gates ≤ targetT by simpa using hT))
    ((Code.ofProgram (embeddedCircuit hN code).program ((embeddedCircuit hN code).output 0)).pad
      (targetT-(embeddedCircuit hN code).gates))

@[simp] theorem embedCode_eval {n t targetN targetT : Nat} (hN : n ≤ targetN) (hT : t ≤ targetT)
    (code : Code n t) (x : Fin targetN → Bool) :
    (embedCode hN hT code).eval x = code.eval (restrictInput hN x) := by
  simp only [embedCode, SourceCircuitCompiler.castCode_eval, Code.pad_eval, Code.ofProgram_eval]
  change (embeddedCircuit hN code).eval x 0 = _
  rw [embeddedCircuit, Circuit.eval_relabel, codeCircuit_eval]
  rfl

/-- Equal functions on the original full domain remain equal on every native
input, and the input embedding does not accidentally identify unequal functions. -/
theorem embedCode_equal_functions_iff {n t u targetN targetT : Nat}
    (hN : n ≤ targetN) (ht : t ≤ targetT) (hu : u ≤ targetT)
    (left : Code n t) (right : Code n u) :
    (embedCode hN ht left).eval = (embedCode hN hu right).eval ↔ left.eval = right.eval := by
  constructor
  · intro h
    funext x
    simpa only [embedCode_eval, restrict_extend] using congrFun h (extendInput hN x)
  · intro h
    funext x
    simpa only [embedCode_eval] using congrFun h (restrictInput hN x)

@[simp] theorem embedCode_size {n t targetN targetT : Nat} (hN : n ≤ targetN) (hT : t ≤ targetT)
    (code : Code n t) : (embedCode hN hT code).program.gates = targetT := Code.program_gates _

/-- Same target capacity gives equal actual stored sizes, independently of the
source code, its padding or its old capacity. -/
theorem embedCode_equal_size {n t u targetN targetT : Nat}
    (hN : n ≤ targetN) (ht : t ≤ targetT) (hu : u ≤ targetT)
    (left : Code n t) (right : Code n u) :
    (embedCode hN ht left).program.gates = (embedCode hN hu right).program.gates := by simp

/-- Concrete native descriptor semantics also preserve every input word. -/
theorem embedCode_descriptor_eval {n t targetN targetT : Nat}
    (hN : n ≤ targetN) (hT : t ≤ targetT) (code : Code n t) (x : Fin targetN → Bool) :
    (graph targetN targetT).eval (embedCode hN hT code).serialize.bits x =
      code.eval (restrictInput hN x) := by
  rw [graph_serialize_eval, embedCode_eval]

/-- A pinned zero-output program is closed by the same genuine three-gate prefix. -/
def zeroPinnedCode (n : Nat) : Code (n+2) 0 where
  gate := fun j => Fin.elim0 j
  output := (0 : Fin 2).natAdd n

def zeroCode {n targetT : Nat} (seed : Fin n) (hT : 3 ≤ targetT) : Code n targetT :=
  embedCode (Nat.le_refl n) hT (closedCode seed (zeroPinnedCode n))

@[simp] theorem zeroCode_eval {n targetT : Nat} (seed : Fin n) (hT : 3 ≤ targetT)
    (x : Fin n → Bool) : (zeroCode seed hT).eval x = false := by
  rw [zeroCode, embedCode_eval, closedCode_eval]
  simp [zeroPinnedCode, Code.eval, Code.program, NandProgram.eval, SourcePaddingCircuit.rawInputs]

@[simp] theorem zeroCode_size {n targetT : Nat} (seed : Fin n) (hT : 3 ≤ targetT) :
    (zeroCode seed hT).program.gates = targetT := Code.program_gates _

end NuSeal.EncodedIOCircuitEnvelope

#print axioms NuSeal.EncodedIOCircuitEnvelope.restrictInput
#print axioms NuSeal.EncodedIOCircuitEnvelope.extendInput
#print axioms NuSeal.EncodedIOCircuitEnvelope.restrict_extend
#print axioms NuSeal.EncodedIOCircuitEnvelope.embeddedCircuit
#print axioms NuSeal.EncodedIOCircuitEnvelope.embeddedCircuit_gates
#print axioms NuSeal.EncodedIOCircuitEnvelope.embedCode
#print axioms NuSeal.EncodedIOCircuitEnvelope.embedCode_eval
#print axioms NuSeal.EncodedIOCircuitEnvelope.embedCode_equal_functions_iff
#print axioms NuSeal.EncodedIOCircuitEnvelope.embedCode_size
#print axioms NuSeal.EncodedIOCircuitEnvelope.embedCode_equal_size
#print axioms NuSeal.EncodedIOCircuitEnvelope.embedCode_descriptor_eval
#print axioms NuSeal.EncodedIOCircuitEnvelope.zeroPinnedCode
#print axioms NuSeal.EncodedIOCircuitEnvelope.zeroCode
#print axioms NuSeal.EncodedIOCircuitEnvelope.zeroCode_eval
#print axioms NuSeal.EncodedIOCircuitEnvelope.zeroCode_size
