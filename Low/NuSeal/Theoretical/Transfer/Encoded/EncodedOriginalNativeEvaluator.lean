import Theoretical.Primitives.Interfaces.EncodedOriginalNativeIOBounds
import Theoretical.Recovery.CompiledSourceRecovery

/-! Actual native classical program evaluation supplies the source evaluator g.
The native evaluator has ordinary code/input wires and no external constant
pins. The existing Compiler.EvaluatorGraph interface supplies its own checked
zero/one pins, so ordinary wire relabeling pads the shorter source input with
zeros and selects the first native output. Its complete syntax and wire bound
are derived before Comp, image/gc roles or an attacker are chosen.

The sole functionality hypothesis is the original native perfect-iO condition:
on every positive-mass obfuscator output and every native raw input, the actual
native evaluator returns the original native circuit's full output vector. -/
noncomputable section
namespace NuSeal.EncodedOriginalNativeEvaluator
open Compiler NandArithmetic UniversalNand EncodedOracleDAG WrapperResources
open FiniteRealLaw EncodedOriginalNativeIOBounds EncodedSourceIOPins EncodedNativeIOFraming

/-- Native ordinary finite NAND evaluation code and its actual gate bound. -/
structure EvaluatorFamily (native : IOFamily) where
  circuit : ∀ lam, NandArithmetic.Circuit (native.nativeCodeWidth lam+native.nativeInputs lam) 3
  gates_polynomial : PolynomiallyBounded (fun lam => (circuit lam).gates)

/-- Wire-only adaptation to the Compiler graph's existing checked input pins. -/
def evaluatorMap (s n targetN : Nat) : Fin (s+targetN) → Fin (s+(n+2)) :=
  Fin.addCases (fun i => descriptorSlot i) (fun i =>
    if h : i.val < n then secretSlot ⟨i.val,h⟩ else zeroSlot s n)

theorem evaluatorMap_inputs {s n targetN : Nat} (hfit : n ≤ targetN)
    (code : Fin s → Bool) (x : Fin n → Bool) :
    evaluatorInputs code x ∘ evaluatorMap s n targetN =
      Fin.append code (EncodedIOCircuitEnvelope.extendInput hfit x) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [evaluatorMap]
  · by_cases hj : j.val < n
    · simp [evaluatorMap, hj, EncodedIOCircuitEnvelope.extendInput]
    · simp [evaluatorMap, hj, EncodedIOCircuitEnvelope.extendInput]

namespace EvaluatorFamily
variable {native : IOFamily}

/-- Exactly native perfect functionality, without a local evaluator identity
or an independently asserted SourceIOCorrect interface. -/
def Perfect (eval : EvaluatorFamily native) : Prop :=
  ∀ lam (program : native.Executable lam) (code : Fin (native.nativeCodeWidth lam) → Bool),
    0 < ((native.obfuscate lam).law (codeVectorBits program)).weight code →
      ∀ x : Fin (native.nativeInputs lam) → Bool,
        (eval.circuit lam).eval (Fin.append code x) = vectorRun program x

/-- The actual source evaluator DAG, independent of all descriptor values. -/
def sourceCircuit (eval : EvaluatorFamily native) (role : Nat → Nat) (N : Nat) :
    NandArithmetic.Circuit
      (native.nativeCodeWidth (role N)+(SourceProgramSerialization.sourceFamilyLength N+2)) 3 :=
  (eval.circuit (role N)).relabel
    (evaluatorMap (native.nativeCodeWidth (role N)) (SourceProgramSerialization.sourceFamilyLength N)
      (native.nativeInputs (role N)))

def sourceWires (eval : EvaluatorFamily native) (role : Nat → Nat)
    (_inputFits : ∀ N, SourceProgramSerialization.sourceFamilyLength N ≤ native.nativeInputs (role N))
    (N : Nat) : Nat := (eval.sourceCircuit role N).wires

/-- No correctness or resource certificate is inserted into EvaluatorGraph. -/
def sourceGraph (eval : EvaluatorFamily native) (role : Nat → Nat)
    (inputFits : ∀ N, SourceProgramSerialization.sourceFamilyLength N ≤ native.nativeInputs (role N))
    (N : Nat) : EvaluatorGraph (native.nativeCodeWidth (role N))
      (SourceProgramSerialization.sourceFamilyLength N) (eval.sourceWires role inputFits N) where
  program := (eval.sourceCircuit role N).program
  output := (eval.sourceCircuit role N).output 0

/-- Every ordinary source input is padded and evaluated, without canonicality
checks or restriction to points/accepting source instances. -/
theorem sourceGraph_eval (eval : EvaluatorFamily native) (role : Nat → Nat)
    (inputFits : ∀ N, SourceProgramSerialization.sourceFamilyLength N ≤ native.nativeInputs (role N))
    (N : Nat) (code : Fin (native.nativeCodeWidth (role N)) → Bool)
    (x : Fin (SourceProgramSerialization.sourceFamilyLength N) → Bool) :
    (eval.sourceGraph role inputFits N).eval code x =
      (eval.circuit (role N)).eval
        (Fin.append code (EncodedIOCircuitEnvelope.extendInput (inputFits N) x)) 0 := by
  change (eval.sourceCircuit role N).eval (evaluatorInputs code x) 0 = _
  rw [sourceCircuit, NandArithmetic.Circuit.eval_relabel, evaluatorMap_inputs (inputFits N)]

/-- Complete graph wires equal its real input wires plus the native NAND gates. -/
theorem sourceWires_eq (eval : EvaluatorFamily native) (role : Nat → Nat)
    (inputFits : ∀ N, SourceProgramSerialization.sourceFamilyLength N ≤ native.nativeInputs (role N))
    (N : Nat) :
    eval.sourceWires role inputFits N =
      native.nativeCodeWidth (role N)+(SourceProgramSerialization.sourceFamilyLength N+2)+
        (eval.circuit (role N)).gates := by
  have hw := (eval.sourceCircuit role N).program.wire_count
  have hg : (eval.sourceCircuit role N).program.gates = (eval.circuit (role N)).gates :=
    NandArithmetic.Circuit.gates_relabel _ _
  rw [hg] at hw
  exact hw

/-- The actual m(N) of this constructed graph is polynomial from native code
and its public role. No H/fresh/test budget or local graph bound is assumed. -/
theorem sourceGraph_polynomial (eval : EvaluatorFamily native) (role : Nat → Nat)
    (hrole : PolynomiallyBounded role)
    (inputFits : ∀ N, SourceProgramSerialization.sourceFamilyLength N ≤ native.nativeInputs (role N)) :
    PolynomiallyBounded (eval.sourceWires role inputFits) := by
  have hc := polynomiallyBounded_comp native.nativeCodeWidth_poly hrole
  have hg := polynomiallyBounded_comp eval.gates_polynomial hrole
  have hinput := polynomiallyBounded_add hc
    (polynomiallyBounded_add SourceProgramSerialization.sourceFamilyLength_polynomiallyBounded
      (polynomiallyBounded_const 2))
  exact polynomiallyBounded_of_le (polynomiallyBounded_add hinput hg)
    (fun N => (eval.sourceWires_eq role inputFits N).le)

/-- The original local SourceIOCorrect premise is now a theorem for the actual
constructed source program and evaluator graph. The only functionality premise
is native perfect-iO evaluation, applied after proved preprocessing-law equality. -/
theorem source_correct (eval : EvaluatorFamily native) (role : Nat → Nat)
    (inputFits : ∀ N, SourceProgramSerialization.sourceFamilyLength N ≤ native.nativeInputs (role N))
    (gateFits : ∀ N, 3+SourceProgramSerialization.sourceFamilyCapacity N ≤ native.nativeGates (role N))
    (hperfect : eval.Perfect) :
    ∀ N, SourceIOCorrect
      (SourcePaddingCircuit.run (ell := SourceProgramSerialization.sourceFamilyLength N)
        (gates := SourceProgramSerialization.sourceFamilyCapacity N))
      (fun program =>
        (native.sourceProgram role SourceProgramSerialization.sourceFamilySeed inputFits gateFits N).law
          program.serialize.bits)
      (CompiledSourceRecovery.execute (eval.sourceGraph role inputFits N)) := by
  intro N program code hweight
  have hnative : 0 < ((native.obfuscate (role N)).law (codeVectorBits
      (sourceCode (SourceProgramSerialization.sourceFamilySeed N) (inputFits N) (gateFits N) program))).weight code := by
    simpa only [IOFamily.sourceProgram_law] using hweight
  funext x
  rw [CompiledSourceRecovery.execute, sourceGraph_eval]
  rw [hperfect (role N)
    (sourceCode (SourceProgramSerialization.sourceFamilySeed N) (inputFits N) (gateFits N) program)
    code hnative]
  change (EncodedIOCircuitEnvelope.embedCode (inputFits N) (gateFits N)
      (closedCode (SourceProgramSerialization.sourceFamilySeed N) program)).eval
    (EncodedIOCircuitEnvelope.extendInput (inputFits N) (fun i => SourceEncoding.bitToBool (x i))) = _
  rw [EncodedIOCircuitEnvelope.embedCode_eval, EncodedIOCircuitEnvelope.restrict_extend,
    closedCode_original_run]

end EvaluatorFamily
end NuSeal.EncodedOriginalNativeEvaluator

#print axioms NuSeal.EncodedOriginalNativeEvaluator.EvaluatorFamily
#print axioms NuSeal.EncodedOriginalNativeEvaluator.evaluatorMap
#print axioms NuSeal.EncodedOriginalNativeEvaluator.evaluatorMap_inputs
#print axioms NuSeal.EncodedOriginalNativeEvaluator.EvaluatorFamily.Perfect
#print axioms NuSeal.EncodedOriginalNativeEvaluator.EvaluatorFamily.sourceCircuit
#print axioms NuSeal.EncodedOriginalNativeEvaluator.EvaluatorFamily.sourceWires
#print axioms NuSeal.EncodedOriginalNativeEvaluator.EvaluatorFamily.sourceGraph
#print axioms NuSeal.EncodedOriginalNativeEvaluator.EvaluatorFamily.sourceGraph_eval
#print axioms NuSeal.EncodedOriginalNativeEvaluator.EvaluatorFamily.sourceWires_eq
#print axioms NuSeal.EncodedOriginalNativeEvaluator.EvaluatorFamily.sourceGraph_polynomial
#print axioms NuSeal.EncodedOriginalNativeEvaluator.EvaluatorFamily.source_correct
