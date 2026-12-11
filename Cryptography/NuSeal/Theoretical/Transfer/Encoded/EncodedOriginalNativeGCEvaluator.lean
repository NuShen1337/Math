import Theoretical.Transfer.Encoded.EncodedOriginalNativeEvaluator
import Theoretical.Transfer.Classical.ClassicalOracleBackendResources

/-! The same actual native evaluator implements local GC execution. Short raw
label inputs are padded with zeros by a three-NAND constant circuit, all three
native output bits are retained, and the two Option layers use the original
total decoding convention. Native perfect functionality proves GC correctness
for every supported output of the actual gcProgram and every raw label word. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.EncodedOriginalNativeGCEvaluator
open EncodedOracleDAG FiniteRealLaw WrapperResources
open EncodedOriginalNativeIOBounds EncodedOriginalNativeEvaluator
open EncodedNativeIOFraming EncodedSourceIOPins

/-- Native code is preserved, input data is preserved, and every added native
input receives the same actual synthesized false wire. One seed bit suffices. -/
def padCircuit (s n target : Nat) : NandArithmetic.Circuit (s+n+1) (s+target) :=
  ((NandArithmetic.Circuit.select (Fin.castAdd 1)).fanout
    (KESelectorCircuit.constants (Fin.last (s+n)))).mapOutput
      (Fin.addCases (fun i => (i.castAdd n).castAdd 2) (fun i =>
        if hi : i.val < n then ((⟨i.val,hi⟩ : Fin n).natAdd s).castAdd 2
        else (0 : Fin 2).natAdd (s+n)))

theorem padCircuit_eval {s n target : Nat} (inputFit : n ≤ target)
    (code : Bits s) (raw : Bits n) (seed : Bits 1) :
    (padCircuit s n target).eval (Fin.append (Fin.append code raw) seed) =
      Fin.append code (EncodedIOCircuitEnvelope.extendInput inputFit raw) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [padCircuit, Function.comp_def]
  · by_cases hj : j.val < n
    · simp [padCircuit, Function.comp_def, hj, EncodedIOCircuitEnvelope.extendInput]
      change Fin.append (Fin.append code raw) (fun i : Fin 2 => i.val == 1)
        (((⟨j.val,hj⟩ : Fin n).natAdd s).castAdd 2) = raw ⟨j.val,hj⟩
      simp only [Fin.append_left, Fin.append_right]
    · simp [padCircuit, Function.comp_def, hj, EncodedIOCircuitEnvelope.extendInput]

@[simp] theorem padCircuit_gates (s n target : Nat) :
    (padCircuit s n target).gates = 3 := by simp [padCircuit]

/-- Exact ordinary three-bit output interpretation. Outer rejection and an
accepted inner none are distinct results. -/
def decodeBits (bits : Bits 3) : Option (Option Bool) :=
  (GarblingCircuit.decodeOutput (o := 2) bits).map KESelectorCircuit.parseOutput

variable {native : IOFamily}

def runBits (eval : EvaluatorFamily native) (lam : Nat) {n : Nat}
    (inputFit : n ≤ native.nativeInputs lam)
    (code : Bits (native.nativeCodeWidth lam)) (raw : Bits n) : Bits 3 :=
  (eval.circuit lam).eval (Fin.append code (EncodedIOCircuitEnvelope.extendInput inputFit raw))

def execute (eval : EvaluatorFamily native) (lam : Nat) {n : Nat}
    (inputFit : n ≤ native.nativeInputs lam)
    (code : Bits (native.nativeCodeWidth lam)) (raw : Bits n) : Option (Option Bool) :=
  decodeBits (runBits eval lam inputFit code raw)

/-- A real classical program produces the complete three-bit result. Its one
fair seed is explicitly reserved and both seed values have the same output. -/
def primitive (eval : EvaluatorFamily native) (lam : Nat) {n : Nat}
    (_inputFit : n ≤ native.nativeInputs lam) :
    ClassicalOracleBackend.Primitive (native.nativeCodeWidth lam+n) 3 where
  coins := 1
  circuit := (padCircuit (native.nativeCodeWidth lam) n (native.nativeInputs lam)).comp (eval.circuit lam)

theorem primitive_run (eval : EvaluatorFamily native) (lam : Nat) {n : Nat}
    (inputFit : n ≤ native.nativeInputs lam)
    (code : Bits (native.nativeCodeWidth lam)) (raw : Bits n) (seed : Bits 1) :
    (primitive eval lam inputFit).run (Fin.append code raw) seed =
      runBits eval lam inputFit code raw := by
  unfold ClassicalOracleBackend.Primitive.run primitive runBits
  rw [NandArithmetic.Circuit.eval_comp, padCircuit_eval inputFit]

theorem primitive_law (eval : EvaluatorFamily native) (lam : Nat) {n : Nat}
    (inputFit : n ≤ native.nativeInputs lam)
    (code : Bits (native.nativeCodeWidth lam)) (raw : Bits n) :
    (primitive eval lam inputFit).law (Fin.append code raw) =
      pure (runBits eval lam inputFit code raw) := by
  apply eq_of_expect_eq
  intro test
  simp only [ClassicalOracleBackend.Primitive.law, expect_map, expect_pure]
  change (uniform (Bits 1)).expect (fun seed =>
    test ((primitive eval lam inputFit).run (Fin.append code raw) seed)) = _
  simp only [primitive_run, expect_const]

theorem decoded_primitive_law (eval : EvaluatorFamily native) (lam : Nat) {n : Nat}
    (inputFit : n ≤ native.nativeInputs lam)
    (code : Bits (native.nativeCodeWidth lam)) (raw : Bits n) :
    ((primitive eval lam inputFit).law (Fin.append code raw)).map decodeBits =
      pure (execute eval lam inputFit code raw) := by
  rw [primitive_law, law_map_pure]
  rfl

@[simp] theorem primitive_gates (eval : EvaluatorFamily native) (lam : Nat) {n : Nat}
    (inputFit : n ≤ native.nativeInputs lam) :
    (primitive eval lam inputFit).circuit.gates = 3+(eval.circuit lam).gates := by
  simp [primitive]

/-- All local input sizes and complete classical evaluation resources follow
from the actual native evaluator, the fixed role and the public input fit. -/
theorem primitive_polynomialFamily (eval : EvaluatorFamily native) (role : Nat → Nat)
    (hrole : PolynomiallyBounded role) {n : Nat → Nat}
    (inputFits : ∀ N, n N ≤ native.nativeInputs (role N)) :
    ClassicalOracleBackend.PolynomialFamily (fun N => primitive eval (role N) (inputFits N)) := by
  have hn := polynomiallyBounded_of_le
    (polynomiallyBounded_comp native.nativeInputs_poly hrole) inputFits
  have hs := polynomiallyBounded_comp native.nativeCodeWidth_poly hrole
  apply ClassicalOracleBackend.polynomialFamily_of_dimensions _
    (polynomiallyBounded_add hs hn) (polynomiallyBounded_const 1) (polynomiallyBounded_const 3)
  simpa only [primitive_gates] using polynomiallyBounded_add (polynomiallyBounded_const 3)
    (polynomiallyBounded_comp eval.gates_polynomial hrole)

/-- The local hGC interface is a theorem about the same native perfect
evaluator and actual framed gcIO algorithm, not a new correctness premise. -/
theorem gc_correct (eval : EvaluatorFamily native) (role : Nat → Nat)
    {a r k fg cg : Nat → Nat} (seed : ∀ N, Fin (a N*(1+r N)))
    (inputFits : ∀ N, a N*(1+r N) ≤ native.nativeInputs (role N))
    (gateFits : ∀ N, 3+GarblingCircuit.gateCapacity (a N) (k N) 2 (fg N) (cg N) ≤
      native.nativeGates (role N)) (hPerfect : eval.Perfect) (N : Nat) :
    Garbling.IOPrimitiveCorrect GarblingCircuit.runOption
      (fun program : GarblingCircuit.Executable (a N) (r N) (k N) 2 (fg N) (cg N) =>
        (native.gcProgram role seed inputFits gateFits N).law (GarblingCircuit.description program))
      (execute eval (role N) (inputFits N)) := by
  intro program code hweight
  have hnative : 0 < ((native.obfuscate (role N)).law
      (codeVectorBits (gcCode (seed N) (inputFits N) (gateFits N) program))).weight code := by
    change 0 < ((native.gcProgram role seed inputFits gateFits N).law (codeVectorBits program)).weight code at hweight
    simpa only [IOFamily.gcProgram_law] using hweight
  funext raw
  unfold execute runBits
  rw [hPerfect (role N) (gcCode (seed N) (inputFits N) (gateFits N) program) code hnative,
    gcCode_run, EncodedIOCircuitEnvelope.restrict_extend, closedVector_gc_run]
  rfl

end NuSeal.EncodedOriginalNativeGCEvaluator

#print axioms NuSeal.EncodedOriginalNativeGCEvaluator.padCircuit
#print axioms NuSeal.EncodedOriginalNativeGCEvaluator.padCircuit_eval
#print axioms NuSeal.EncodedOriginalNativeGCEvaluator.padCircuit_gates
#print axioms NuSeal.EncodedOriginalNativeGCEvaluator.decodeBits
#print axioms NuSeal.EncodedOriginalNativeGCEvaluator.runBits
#print axioms NuSeal.EncodedOriginalNativeGCEvaluator.execute
#print axioms NuSeal.EncodedOriginalNativeGCEvaluator.primitive
#print axioms NuSeal.EncodedOriginalNativeGCEvaluator.primitive_run
#print axioms NuSeal.EncodedOriginalNativeGCEvaluator.primitive_law
#print axioms NuSeal.EncodedOriginalNativeGCEvaluator.decoded_primitive_law
#print axioms NuSeal.EncodedOriginalNativeGCEvaluator.primitive_gates
#print axioms NuSeal.EncodedOriginalNativeGCEvaluator.primitive_polynomialFamily
#print axioms NuSeal.EncodedOriginalNativeGCEvaluator.gc_correct
