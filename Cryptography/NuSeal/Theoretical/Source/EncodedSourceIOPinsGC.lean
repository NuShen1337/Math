import Theoretical.Source.EncodedSourceIOPins
import Theoretical.Recovery.ConcreteKEExtraction

/-! Pin closure for every stored garbling output. All full Boolean outputs
are retained, including rejection payloads; no Option-decoding equivalence is
used. The original KE arity supplies a real seed input without an added
positivity hypothesis. -/
noncomputable section
namespace NuSeal.EncodedSourceIOPins
open Compiler NandArithmetic UniversalNand
open scoped BigOperators

/-- Each stored output DAG receives its own ordinary three-gate constant prefix. -/
def closedVector {n t outputs : Nat} (seed : Fin n) (code : Fin outputs → Code (n+2) t) :
    Fin outputs → Code n (3+t) := fun i => closedCode seed (code i)

def vectorRun {n t outputs : Nat} (code : Fin outputs → Code n t) (x : Fin n → Bool) :
    Fin outputs → Bool := fun i => (code i).eval x

def vectorSize {n t outputs : Nat} (code : Fin outputs → Code n t) : Nat :=
  ∑ i, (code i).program.gates

@[simp] theorem closedVector_run {n t outputs : Nat} (seed : Fin n)
    (code : Fin outputs → Code (n+2) t) (x : Fin n → Bool) :
    vectorRun (closedVector seed code) x =
      fun i => (code i).eval (SourcePaddingCircuit.rawInputs x) := by
  funext i
  exact closedCode_eval seed (code i) x

@[simp] theorem closedVector_size {n t outputs : Nat} (seed : Fin n)
    (code : Fin outputs → Code (n+2) t) :
    vectorSize (closedVector seed code) = vectorSize code + 3*outputs := by
  simp only [vectorSize, closedVector, Code.program_gates]
  simp
  ring

/-- Complete actual garbling bits, not decoded Option outputs, are equal. -/
theorem closedVector_gc_run {a r k o fg cg : Nat} (seed : Fin (a*(1+r)))
    (code : GarblingCircuit.Executable a r k o fg cg) (x : GarblingCircuit.Raw a r) :
    vectorRun (closedVector seed code) x = GarblingCircuit.runBits code x := by
  rw [closedVector_run]
  rfl

theorem closedVector_gc_equal_functions {a r k o fg cg : Nat} (seed : Fin (a*(1+r)))
    (left right : GarblingCircuit.Executable a r k o fg cg) :
    vectorRun (closedVector seed left) = vectorRun (closedVector seed right) ↔
      GarblingCircuit.runBits left = GarblingCircuit.runBits right := by
  simp only [funext_iff, closedVector_gc_run]

/-- Stored size grows by exactly three gates per original observable output. -/
theorem closedVector_gc_size {a r k o fg cg : Nat} (seed : Fin (a*(1+r)))
    (code : GarblingCircuit.Executable a r k o fg cg) :
    vectorSize (closedVector seed code) = GarblingCircuit.size code + 3*(1+o) :=
  closedVector_size seed code

theorem closedVector_gc_equal_size {a r k o fg cg : Nat} (seed : Fin (a*(1+r)))
    (left right : GarblingCircuit.Executable a r k o fg cg)
    (hsize : GarblingCircuit.size left = GarblingCircuit.size right) :
    vectorSize (closedVector seed left) = vectorSize (closedVector seed right) := by
  rw [closedVector_gc_size, closedVector_gc_size, hsize]

/-- The actual original KE arity contains at least its message coordinate. -/
theorem originalGC_input_pos {s a m : Nat} (g : Compiler.EvaluatorGraph s a m)
    (N payloadLength r : Nat) : 0 < ConcreteKEExtraction.arity g N payloadLength * (1+r) := by
  have harity : 0 < ConcreteKEExtraction.arity g N payloadLength := by
    unfold ConcreteKEExtraction.arity KE.knownCount
    omega
  exact Nat.mul_pos harity (by omega)

def originalGCSeed {s a m : Nat} (g : Compiler.EvaluatorGraph s a m)
    (N payloadLength r : Nat) : Fin (ConcreteKEExtraction.arity g N payloadLength * (1+r)) :=
  ⟨0, originalGC_input_pos g N payloadLength r⟩

def originalGCCode {s a m : Nat} (g : Compiler.EvaluatorGraph s a m)
    (N payloadLength : Nat) {r k fg : Nat}
    (code : ConcreteKEExtraction.GCExecutable g N payloadLength r k fg) :=
  closedVector (originalGCSeed g N payloadLength r) code

theorem originalGCCode_run {s a m : Nat} (g : Compiler.EvaluatorGraph s a m)
    (N payloadLength : Nat) {r k fg : Nat}
    (code : ConcreteKEExtraction.GCExecutable g N payloadLength r k fg)
    (x : GarblingCircuit.Raw (ConcreteKEExtraction.arity g N payloadLength) r) :
    vectorRun (originalGCCode g N payloadLength code) x = GarblingCircuit.runBits code x :=
  closedVector_gc_run (originalGCSeed g N payloadLength r) code x

end NuSeal.EncodedSourceIOPins

#print axioms NuSeal.EncodedSourceIOPins.closedVector
#print axioms NuSeal.EncodedSourceIOPins.vectorRun
#print axioms NuSeal.EncodedSourceIOPins.vectorSize
#print axioms NuSeal.EncodedSourceIOPins.closedVector_run
#print axioms NuSeal.EncodedSourceIOPins.closedVector_size
#print axioms NuSeal.EncodedSourceIOPins.closedVector_gc_run
#print axioms NuSeal.EncodedSourceIOPins.closedVector_gc_equal_functions
#print axioms NuSeal.EncodedSourceIOPins.closedVector_gc_size
#print axioms NuSeal.EncodedSourceIOPins.closedVector_gc_equal_size
#print axioms NuSeal.EncodedSourceIOPins.originalGC_input_pos
#print axioms NuSeal.EncodedSourceIOPins.originalGCSeed
#print axioms NuSeal.EncodedSourceIOPins.originalGCCode
#print axioms NuSeal.EncodedSourceIOPins.originalGCCode_run
