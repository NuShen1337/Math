import Theoretical.Source.EncodedSourceIOPinsVectorSerialization
import Theoretical.Source.EncodedSourceIOPinsGC
import Theoretical.Transfer.Encoded.EncodedNativeIOSpecialization
import Theoretical.Circuits.EncodedIOCircuitEnvelopeSerialization

/-! Concrete fixed three-output native iO descriptor framing. Every descriptor
bit is computed by NAND syntax. Native envelope fits are explicit inputs;
neither source nor garbling output sizes determine an earlier source capacity. -/
noncomputable section
namespace NuSeal.EncodedNativeIOFraming
open NandArithmetic UniversalNand EncodedSourceIOPins WrapperResources
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2048

/-- Pack the input descriptor followed by two fixed zero-code descriptors.
One actual three-gate pair supplies every constant bit in both fixed rows. -/
def packSourceBits {width : Nat} (seed : Fin width) (zeroBits : Fin width → Bool) :
    Circuit width (3*width) :=
  ((Circuit.select id).fanout (KESelectorCircuit.constants seed)).mapOutput (fun i =>
    if (finProdFinEquiv.symm i).1 = 0 then (finProdFinEquiv.symm i).2.castAdd 2
    else ((if zeroBits (finProdFinEquiv.symm i).2 then (1 : Fin 2) else 0).natAdd width))

theorem packSourceBits_eval {width : Nat} (seed : Fin width) (zeroBits x : Fin width → Bool) :
    (packSourceBits seed zeroBits).eval x = fun i =>
      if (finProdFinEquiv.symm i).1 = 0 then x (finProdFinEquiv.symm i).2
      else zeroBits (finProdFinEquiv.symm i).2 := by
  funext i
  simp only [packSourceBits, Circuit.eval_mapOutput, Circuit.eval_fanout,
    Circuit.eval_select, Function.comp_id, KESelectorCircuit.constants_eval, Function.comp_apply]
  split_ifs with hi hb <;> simp_all

@[simp] theorem packSourceBits_gates {width : Nat} (seed : Fin width)
    (zeroBits : Fin width → Bool) : (packSourceBits seed zeroBits).gates = 3 := by
  simp [packSourceBits]

theorem packSourceBits_code {n t : Nat} (seed : Fin (descriptionBits n t))
    (code zero : Code n t) :
    (packSourceBits seed zero.serialize.bits).eval code.serialize.bits =
      codeVectorBits (fun i : Fin 3 => if i = 0 then code else zero) := by
  rw [packSourceBits_eval]
  funext i
  simp only [codeVectorBits]
  split_ifs <;> rfl

/-- Exactly three native full-output DAGs at one previously fixed envelope. -/
abbrev NativeExecutable (targetN targetT : Nat) := Fin 3 → Code targetN targetT

def sourceCode {n t targetN targetT : Nat} (seed : Fin n)
    (hN : n ≤ targetN) (hT : 3+t ≤ targetT) (code : Code (n+2) t) :
    NativeExecutable targetN targetT := fun i =>
  if i = 0 then EncodedIOCircuitEnvelope.embedCode hN hT (closedCode seed code)
  else EncodedIOCircuitEnvelope.zeroCode (Fin.castLE hN seed) (by omega)

def gcCode {n t targetN targetT : Nat} (seed : Fin n)
    (hN : n ≤ targetN) (hT : 3+t ≤ targetT) (code : Fin 3 → Code (n+2) t) :
    NativeExecutable targetN targetT := fun i =>
  EncodedIOCircuitEnvelope.embedCode hN hT (closedCode seed (code i))

@[simp] theorem native_size {targetN targetT : Nat} (code : NativeExecutable targetN targetT) :
    vectorSize code = 3*targetT := by
  simp [vectorSize, Code.program_gates, Nat.mul_comm]

/-- Pin closure, actual embedding/padding, and two explicitly zero outputs
preserve exactly the original source function, including every raw input. -/
theorem sourceCode_equal_functions_iff {n t targetN targetT : Nat} (seed : Fin n)
    (hN : n ≤ targetN) (hT : 3+t ≤ targetT) (left right : Code (n+2) t) :
    vectorRun (sourceCode seed hN hT left) = vectorRun (sourceCode seed hN hT right) ↔
      SourcePaddingCircuit.run left = SourcePaddingCircuit.run right := by
  constructor
  · intro h
    apply (closedCode_eval_eq_iff seed left right).mp
    funext x
    have hx := congrFun (congrFun h (EncodedIOCircuitEnvelope.extendInput hN x)) (0 : Fin 3)
    simpa only [vectorRun, sourceCode, ite_eq_left rfl, ite_true, EncodedIOCircuitEnvelope.embedCode_eval,
      EncodedIOCircuitEnvelope.restrict_extend] using hx
  · intro h
    have hc := (closedCode_eval_eq_iff seed left right).mpr h
    funext x i
    by_cases hi : i = 0
    · simpa only [vectorRun, sourceCode, ite_eq_left hi, EncodedIOCircuitEnvelope.embedCode_eval] using
        congrFun hc (EncodedIOCircuitEnvelope.restrictInput hN x)
    · simp only [vectorRun, sourceCode, ite_eq_right hi]

theorem gcCode_run {n t targetN targetT : Nat} (seed : Fin n)
    (hN : n ≤ targetN) (hT : 3+t ≤ targetT) (code : Fin 3 → Code (n+2) t)
    (x : Fin targetN → Bool) :
    vectorRun (gcCode seed hN hT code) x =
      vectorRun (closedVector seed code) (EncodedIOCircuitEnvelope.restrictInput hN x) := by
  funext i
  exact EncodedIOCircuitEnvelope.embedCode_eval hN hT (closedCode seed (code i)) x

/-- No full native input or output bit is discarded from the equality condition. -/
theorem gcCode_equal_functions_iff {n t targetN targetT : Nat} (seed : Fin n)
    (hN : n ≤ targetN) (hT : 3+t ≤ targetT) (left right : Fin 3 → Code (n+2) t) :
    vectorRun (gcCode seed hN hT left) = vectorRun (gcCode seed hN hT right) ↔
      vectorRun (closedVector seed left) = vectorRun (closedVector seed right) := by
  constructor
  · intro h
    funext x
    simpa only [gcCode_run, EncodedIOCircuitEnvelope.restrict_extend] using
      congrFun h (EncodedIOCircuitEnvelope.extendInput hN x)
  · intro h
    funext x
    simpa only [gcCode_run] using congrFun h (EncodedIOCircuitEnvelope.restrictInput hN x)

theorem gcCode_gc_equal_functions {a r k fg cg targetN targetT : Nat}
    (seed : Fin (a*(1+r))) (hN : a*(1+r) ≤ targetN)
    (hT : 3+GarblingCircuit.gateCapacity a k 2 fg cg ≤ targetT)
    (left right : GarblingCircuit.Executable a r k 2 fg cg)
    (hequal : GarblingCircuit.runBits left = GarblingCircuit.runBits right) :
    vectorRun (gcCode seed hN hT left) = vectorRun (gcCode seed hN hT right) :=
  (gcCode_equal_functions_iff seed hN hT left right).mpr
    ((closedVector_gc_equal_functions seed left right).mpr hequal)

/-- Source raw descriptors are transformed by the already proved pin generator,
the actual native-envelope generator, and the fixed three-output packing circuit. -/
def sourcePreprocessor {n t targetN targetT : Nat} (seed : Fin n)
    (hN : n ≤ targetN) (hT : 3+t ≤ targetT) :
    Circuit (descriptionBits (n+2) t) (3*descriptionBits targetN targetT) :=
  ((EncodedSourceIOPins.generator seed t).comp
    (EncodedIOCircuitEnvelope.generator seed hN (3+t) targetT)).comp
    (packSourceBits (EncodedIOCircuitEnvelope.descriptorSeed (Fin.castLE hN seed) targetT)
      (EncodedIOCircuitEnvelope.zeroCode (Fin.castLE hN seed) (by omega)).serialize.bits)

theorem sourcePreprocessor_eval {n t targetN targetT : Nat} (seed : Fin n)
    (hN : n ≤ targetN) (hT : 3+t ≤ targetT) (code : Code (n+2) t) :
    (sourcePreprocessor seed hN hT).eval code.serialize.bits =
      codeVectorBits (sourceCode seed hN hT code) := by
  rw [sourcePreprocessor, Circuit.eval_comp, Circuit.eval_comp,
    EncodedSourceIOPins.generator_eval, EncodedIOCircuitEnvelope.generator_eval seed hN hT,
    packSourceBits_code]
  rfl

def gcPreprocessor {n t targetN targetT : Nat} (seed : Fin n)
    (hN : n ≤ targetN) (_hT : 3+t ≤ targetT) :
    Circuit (3*descriptionBits (n+2) t) (3*descriptionBits targetN targetT) :=
  (EncodedSourceIOPins.vectorGenerator seed t 3).comp
    (EncodedIOCircuitEnvelope.vectorGenerator seed hN (3+t) targetT 3)

theorem gcPreprocessor_eval {n t targetN targetT : Nat} (seed : Fin n)
    (hN : n ≤ targetN) (hT : 3+t ≤ targetT) (code : Fin 3 → Code (n+2) t) :
    (gcPreprocessor seed hN hT).eval (codeVectorBits code) =
      codeVectorBits (gcCode seed hN hT code) := by
  rw [gcPreprocessor, Circuit.eval_comp, EncodedSourceIOPins.vectorGenerator_eval,
    EncodedIOCircuitEnvelope.vectorGenerator_eval seed hN hT]
  rfl

theorem gcPreprocessor_description {a r k fg cg targetN targetT : Nat}
    (seed : Fin (a*(1+r))) (hN : a*(1+r) ≤ targetN)
    (hT : 3+GarblingCircuit.gateCapacity a k 2 fg cg ≤ targetT)
    (code : GarblingCircuit.Executable a r k 2 fg cg) :
    (gcPreprocessor seed hN hT).eval (GarblingCircuit.description code) =
      codeVectorBits (gcCode seed hN hT code) := gcPreprocessor_eval seed hN hT code

/-- The actual source primitive is constructed from the one native algorithm. -/
def sourceProgram {n t targetN targetT nativeOutput localOutput : Nat} (seed : Fin n)
    (hN : n ≤ targetN) (hT : 3+t ≤ targetT)
    (native : ClassicalOracleBackend.Primitive (3*descriptionBits targetN targetT) nativeOutput)
    (post : Circuit nativeOutput localOutput) :
    ClassicalOracleBackend.Primitive (descriptionBits (n+2) t) localOutput :=
  EncodedNativeIOSpecialization.specialize native (sourcePreprocessor seed hN hT) post

theorem sourceProgram_law {n t targetN targetT nativeOutput localOutput : Nat} (seed : Fin n)
    (hN : n ≤ targetN) (hT : 3+t ≤ targetT)
    (native : ClassicalOracleBackend.Primitive (3*descriptionBits targetN targetT) nativeOutput)
    (post : Circuit nativeOutput localOutput) (code : Code (n+2) t) :
    (sourceProgram seed hN hT native post).law code.serialize.bits =
      (native.law (codeVectorBits (sourceCode seed hN hT code))).map post.eval := by
  rw [sourceProgram, EncodedNativeIOSpecialization.specialize_law, sourcePreprocessor_eval]

/-- The actual three-output gcIO primitive uses the same native algorithm. -/
def gcProgram {n t targetN targetT nativeOutput localOutput : Nat} (seed : Fin n)
    (hN : n ≤ targetN) (hT : 3+t ≤ targetT)
    (native : ClassicalOracleBackend.Primitive (3*descriptionBits targetN targetT) nativeOutput)
    (post : Circuit nativeOutput localOutput) :
    ClassicalOracleBackend.Primitive (3*descriptionBits (n+2) t) localOutput :=
  EncodedNativeIOSpecialization.specialize native (gcPreprocessor seed hN hT) post

theorem gcProgram_law {n t targetN targetT nativeOutput localOutput : Nat} (seed : Fin n)
    (hN : n ≤ targetN) (hT : 3+t ≤ targetT)
    (native : ClassicalOracleBackend.Primitive (3*descriptionBits targetN targetT) nativeOutput)
    (post : Circuit nativeOutput localOutput) (code : Fin 3 → Code (n+2) t) :
    (gcProgram seed hN hT native post).law (codeVectorBits code) =
      (native.law (codeVectorBits (gcCode seed hN hT code))).map post.eval := by
  rw [gcProgram, EncodedNativeIOSpecialization.specialize_law, gcPreprocessor_eval]

theorem sourceProgram_law_bind {n t targetN targetT nativeOutput localOutput : Nat} (seed : Fin n)
    (hN : n ≤ targetN) (hT : 3+t ≤ targetT)
    (native : ClassicalOracleBackend.Primitive (3*descriptionBits targetN targetT) nativeOutput)
    (post : Circuit nativeOutput localOutput) (code : Code (n+2) t) :
    (sourceProgram seed hN hT native post).law code.serialize.bits =
      (native.law (codeVectorBits (sourceCode seed hN hT code))).bind
        (EncodedNativeIOSpecialization.decoder post).law := by
  rw [sourceProgram, EncodedNativeIOSpecialization.specialize_law_bind, sourcePreprocessor_eval]

theorem gcProgram_law_bind {n t targetN targetT nativeOutput localOutput : Nat} (seed : Fin n)
    (hN : n ≤ targetN) (hT : 3+t ≤ targetT)
    (native : ClassicalOracleBackend.Primitive (3*descriptionBits targetN targetT) nativeOutput)
    (post : Circuit nativeOutput localOutput) (code : Fin 3 → Code (n+2) t) :
    (gcProgram seed hN hT native post).law (codeVectorBits code) =
      (native.law (codeVectorBits (gcCode seed hN hT code))).bind
        (EncodedNativeIOSpecialization.decoder post).law := by
  rw [gcProgram, EncodedNativeIOSpecialization.specialize_law_bind, gcPreprocessor_eval]

end NuSeal.EncodedNativeIOFraming

#print axioms NuSeal.EncodedNativeIOFraming.packSourceBits
#print axioms NuSeal.EncodedNativeIOFraming.packSourceBits_eval
#print axioms NuSeal.EncodedNativeIOFraming.packSourceBits_gates
#print axioms NuSeal.EncodedNativeIOFraming.packSourceBits_code
#print axioms NuSeal.EncodedNativeIOFraming.NativeExecutable
#print axioms NuSeal.EncodedNativeIOFraming.sourceCode
#print axioms NuSeal.EncodedNativeIOFraming.gcCode
#print axioms NuSeal.EncodedNativeIOFraming.native_size
#print axioms NuSeal.EncodedNativeIOFraming.sourceCode_equal_functions_iff
#print axioms NuSeal.EncodedNativeIOFraming.gcCode_run
#print axioms NuSeal.EncodedNativeIOFraming.gcCode_equal_functions_iff
#print axioms NuSeal.EncodedNativeIOFraming.gcCode_gc_equal_functions
#print axioms NuSeal.EncodedNativeIOFraming.sourcePreprocessor
#print axioms NuSeal.EncodedNativeIOFraming.sourcePreprocessor_eval
#print axioms NuSeal.EncodedNativeIOFraming.gcPreprocessor
#print axioms NuSeal.EncodedNativeIOFraming.gcPreprocessor_eval
#print axioms NuSeal.EncodedNativeIOFraming.gcPreprocessor_description
#print axioms NuSeal.EncodedNativeIOFraming.sourceProgram
#print axioms NuSeal.EncodedNativeIOFraming.sourceProgram_law
#print axioms NuSeal.EncodedNativeIOFraming.gcProgram
#print axioms NuSeal.EncodedNativeIOFraming.gcProgram_law
#print axioms NuSeal.EncodedNativeIOFraming.sourceProgram_law_bind
#print axioms NuSeal.EncodedNativeIOFraming.gcProgram_law_bind
