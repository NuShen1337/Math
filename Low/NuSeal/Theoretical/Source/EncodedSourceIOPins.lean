import Theoretical.Source.SourceProgramSerializationResources
import Theoretical.Circuits.KESelectorCircuit

set_option backward.isDefEq.respectTransparency false

/-! Eliminate the two virtual constant pins in original source code by actual
NAND instructions. The resulting ordinary input is exactly the original raw
word, and every runtime bitword has the original semantics. Three fixed gates
are added uniformly, independently of the circuit, source instance or witness. -/
noncomputable section
namespace NuSeal.EncodedSourceIOPins
open Compiler NandArithmetic UniversalNand SourceEncoding

/-- View the supplied gate-index syntax as the exact same ordinary DAG. -/
def codeCircuit {n t : Nat} (code : Code n t) : Circuit n 1 where
  wires := n+t
  program := code.program
  output := fun _ => code.output

@[simp] theorem codeCircuit_gates {n t : Nat} (code : Code n t) :
    (codeCircuit code).gates = t := Code.program_gates code

@[simp] theorem codeCircuit_eval {n t : Nat} (code : Code n t) (x : Fin n → Bool) :
    (codeCircuit code).eval x 0 = code.eval x := rfl

/-- Keep every input coordinate and synthesize false/true internally. -/
def pinInput {n : Nat} (seed : Fin n) : Circuit n (n+2) :=
  (Circuit.select id).fanout (KESelectorCircuit.constants seed)

@[simp] theorem pinInput_gates {n : Nat} (seed : Fin n) : (pinInput seed).gates = 3 := by
  simp [pinInput]

@[simp] theorem pinInput_eval {n : Nat} (seed : Fin n) (x : Fin n → Bool) :
    (pinInput seed).eval x = SourcePaddingCircuit.rawInputs x := by
  simp only [pinInput, Circuit.eval_fanout, Circuit.eval_select, Function.comp_id,
    KESelectorCircuit.constants_eval]
  rfl

/-- The old pin-taking graph runs after the ordinary three-gate prefix. -/
def closedCircuit {n t : Nat} (seed : Fin n) (code : Code (n+2) t) : Circuit n 1 :=
  (pinInput seed).comp (codeCircuit code)

@[simp] theorem closedCircuit_gates {n t : Nat} (seed : Fin n) (code : Code (n+2) t) :
    (closedCircuit seed code).gates = 3+t := by
  simp [closedCircuit]

/-- A literal bounded code at the one new public capacity. The uniform padding
formula is retained so the existing real serializer applies without an inverse. -/
def closedCode {n t : Nat} (seed : Fin n) (code : Code (n+2) t) : Code n (3+t) :=
  SourceCircuitCompiler.castCode (Nat.add_sub_of_le
    (show (closedCircuit seed code).gates ≤ 3+t by simp))
    ((Code.ofProgram (closedCircuit seed code).program ((closedCircuit seed code).output 0)).pad
      (3+t-(closedCircuit seed code).gates))

/-- All Boolean runtime words are covered, including noncanonical source words. -/
@[simp] theorem closedCode_eval {n t : Nat} (seed : Fin n) (code : Code (n+2) t)
    (x : Fin n → Bool) :
    (closedCode seed code).eval x = code.eval (SourcePaddingCircuit.rawInputs x) := by
  simp only [closedCode, SourceCircuitCompiler.castCode_eval, Code.pad_eval, Code.ofProgram_eval]
  change (closedCircuit seed code).eval x 0 = _
  rw [closedCircuit, Circuit.eval_comp, pinInput_eval, codeCircuit_eval]

/-- The original binary-word interface is unchanged exactly. -/
theorem closedCode_original_run {n t : Nat} (seed : Fin n) (code : Code (n+2) t)
    (x : BinaryWord n) :
    (closedCode seed code).eval (fun i => bitToBool (x i)) = SourcePaddingCircuit.run code x := by
  rw [closedCode_eval]
  rfl

/-- Equality of the source's full intended functions is exactly equality of
ordinary NAND functions after pin closure, with no extra external inputs. -/
theorem closedCode_eval_eq_iff {n t : Nat} (seed : Fin n) (left right : Code (n+2) t) :
    (closedCode seed left).eval = (closedCode seed right).eval ↔
      SourcePaddingCircuit.run left = SourcePaddingCircuit.run right := by
  constructor
  · intro h
    funext x
    simpa only [closedCode_original_run] using congrFun h (fun i => bitToBool (x i))
  · intro h
    funext x
    have hx := congrFun h (fun i => boolToBit (x i))
    simpa only [SourcePaddingCircuit.run, bitToBool_boolToBit, closedCode_eval] using hx

@[simp] theorem closedCode_size {n t : Nat} (seed : Fin n) (code : Code (n+2) t) :
    (closedCode seed code).program.gates = SourcePaddingCircuit.size code + 3 := by
  simp [SourcePaddingCircuit.size]
  omega

/-- Equal original measured sizes remain equal after the fixed prefix. -/
theorem closedCode_size_eq {n t u : Nat} (seed : Fin n)
    (left : Code (n+2) t) (right : Code (n+2) u)
    (hsize : SourcePaddingCircuit.size left = SourcePaddingCircuit.size right) :
    (closedCode seed left).program.gates = (closedCode seed right).program.gates := by
  rw [closedCode_size, closedCode_size, hsize]

/-- The concrete serialized ordinary-input code executes the original function. -/
theorem closedCode_descriptor_eval {n t : Nat} (seed : Fin n) (code : Code (n+2) t)
    (x : Fin n → Bool) :
    (graph n (3+t)).eval (closedCode seed code).serialize.bits x =
      code.eval (SourcePaddingCircuit.rawInputs x) := by
  rw [graph_serialize_eval, closedCode_eval]

/-- Original source parameters supply the seed; no positivity premise remains. -/
def originalSeed (N : Nat) (hN : 16 ≤ N) : Fin (SourcePaddingCircuit.originalLength N hN) :=
  ⟨0, SourceProgramSerialization.originalLength_pos N hN⟩

def originalCode (N : Nat) (hN : 16 ≤ N) (code : SourcePaddingCircuit.originalExecutable N hN) :
    Code (SourcePaddingCircuit.originalLength N hN) (3+SourcePaddingCircuit.originalCapacity N hN) :=
  closedCode (originalSeed N hN) code

theorem originalCode_eval (N : Nat) (hN : 16 ≤ N) (code : SourcePaddingCircuit.originalExecutable N hN)
    (x : BinaryWord (SourcePaddingCircuit.originalLength N hN)) :
    (originalCode N hN code).eval (fun i => bitToBool (x i)) =
      (SourcePaddingCircuit.originalCompiler N hN).run code x :=
  closedCode_original_run (originalSeed N hN) code x

end NuSeal.EncodedSourceIOPins

#print axioms NuSeal.EncodedSourceIOPins.codeCircuit
#print axioms NuSeal.EncodedSourceIOPins.codeCircuit_gates
#print axioms NuSeal.EncodedSourceIOPins.codeCircuit_eval
#print axioms NuSeal.EncodedSourceIOPins.pinInput
#print axioms NuSeal.EncodedSourceIOPins.pinInput_gates
#print axioms NuSeal.EncodedSourceIOPins.pinInput_eval
#print axioms NuSeal.EncodedSourceIOPins.closedCircuit
#print axioms NuSeal.EncodedSourceIOPins.closedCircuit_gates
#print axioms NuSeal.EncodedSourceIOPins.closedCode
#print axioms NuSeal.EncodedSourceIOPins.closedCode_eval
#print axioms NuSeal.EncodedSourceIOPins.closedCode_original_run
#print axioms NuSeal.EncodedSourceIOPins.closedCode_eval_eq_iff
#print axioms NuSeal.EncodedSourceIOPins.closedCode_size
#print axioms NuSeal.EncodedSourceIOPins.closedCode_size_eq
#print axioms NuSeal.EncodedSourceIOPins.closedCode_descriptor_eval
#print axioms NuSeal.EncodedSourceIOPins.originalSeed
#print axioms NuSeal.EncodedSourceIOPins.originalCode
#print axioms NuSeal.EncodedSourceIOPins.originalCode_eval
