import Theoretical.Transfer.Encoded.EncodedNativeIOFraming
import Theoretical.Circuits.EncodedIOCircuitEnvelopeSerializationResources

/-! Derived physical resources of the concrete source/gc native iO adapters.
The public role envelope, fit inequalities, actual native implementation and
output NAND circuit remain explicit; no whole-wrapper security admission is
assumed. All code, tapes, storage, finite control and execution are charged. -/
noncomputable section
namespace NuSeal.EncodedNativeIOFraming
open NandArithmetic UniversalNand WrapperResources NandMachineFamilyResources

/-- Resource reindexing uses the genuine native parameter and a polynomial role
map. This does not transfer any security statement or establish capacity fits. -/
theorem native_family_at_role {input output : Nat → Nat}
    (native : ClassicalOracleBackend.Family input output)
    (hnative : ClassicalOracleBackend.PolynomialFamily native)
    (role : Nat → Nat) (hrole : PolynomiallyBounded role) :
    ClassicalOracleBackend.PolynomialFamily (fun N => native (role N)) :=
  polynomiallyBounded_comp
    (f := fun lam => ClassicalOracleBackend.measuredResource (native lam)) (g := role) hnative hrole

@[simp] theorem sourcePreprocessor_gates {n t targetN targetT : Nat} (seed : Fin n)
    (hN : n ≤ targetN) (hT : 3+t ≤ targetT) :
    (sourcePreprocessor seed hN hT).gates =
      (EncodedSourceIOPins.generator seed t).gates +
      (EncodedIOCircuitEnvelope.generator seed hN (3+t) targetT).gates + 3 := by
  simp only [sourcePreprocessor, Circuit.gates_comp, packSourceBits_gates]

@[simp] theorem gcPreprocessor_gates {n t targetN targetT : Nat} (seed : Fin n)
    (hN : n ≤ targetN) (hT : 3+t ≤ targetT) :
    (gcPreprocessor seed hN hT).gates =
      (EncodedSourceIOPins.vectorGenerator seed t 3).gates +
      (EncodedIOCircuitEnvelope.vectorGenerator seed hN (3+t) targetT 3).gates := by
  simp only [gcPreprocessor, Circuit.gates_comp]

section Family
variable (n t targetN targetT : Nat → Nat) (seed : ∀ lam, Fin (n lam))
  (hN : ∀ lam, n lam ≤ targetN lam) (hT : ∀ lam, 3+t lam ≤ targetT lam)
  (hn : PolynomiallyBounded n) (ht : PolynomiallyBounded t)
  (htargetN : PolynomiallyBounded targetN) (htargetT : PolynomiallyBounded targetT)

include hn ht htargetN htargetT in
theorem sourcePreprocessor_gates_polynomiallyBounded :
    PolynomiallyBounded (fun lam => (sourcePreprocessor (seed lam) (hN lam) (hT lam)).gates) := by
  simp only [sourcePreprocessor_gates]
  exact polynomiallyBounded_add
    (polynomiallyBounded_add
      (EncodedSourceIOPins.generator_gates_polynomiallyBounded n t seed hn ht)
      (EncodedIOCircuitEnvelope.generator_gates_polynomiallyBounded
        n (fun lam => 3+t lam) targetN targetT seed hN hn
        (polynomiallyBounded_add (polynomiallyBounded_const 3) ht) htargetN htargetT))
    (polynomiallyBounded_const 3)

include hn ht htargetN htargetT in
theorem gcPreprocessor_gates_polynomiallyBounded :
    PolynomiallyBounded (fun lam => (gcPreprocessor (seed lam) (hN lam) (hT lam)).gates) := by
  simp only [gcPreprocessor_gates]
  exact polynomiallyBounded_add
    (EncodedSourceIOPins.vectorGenerator_gates_polynomiallyBounded
      n t (fun _ => 3) seed hn ht (polynomiallyBounded_const 3))
    (EncodedIOCircuitEnvelope.vectorGenerator_gates_polynomiallyBounded
      n (fun lam => 3+t lam) targetN targetT seed hN hn
      (polynomiallyBounded_add (polynomiallyBounded_const 3) ht) htargetN htargetT
      (fun _ => 3) (polynomiallyBounded_const 3))

include hn ht htargetN htargetT in
theorem sourcePreprocessor_family_implementation :
    ∃ clock control : Monomial, ∀ lam,
      (ConcreteFramedVerifierTM2.controlBits
        (sourcePreprocessor (seed lam) (hN lam) (hT lam))).length ≤ control.eval lam ∧
      ∀ code : Code (n lam+2) (t lam),
        Nonempty (Turing.TM2OutputsInTime
          (NandTM2Framing.circuitMachine (sourcePreprocessor (seed lam) (hN lam) (hT lam)))
          (List.ofFn code.serialize.bits)
          (some (List.ofFn (EncodedSourceIOPins.codeVectorBits
            (sourceCode (seed lam) (hN lam) (hT lam) code)))) (clock.eval lam)) := by
  obtain ⟨clock, control, h⟩ := exists_polynomial_family_implementation
    (fun lam => sourcePreprocessor (seed lam) (hN lam) (hT lam))
    (EncodedSourceIOPins.generator_input_polynomiallyBounded n t hn ht)
    (sourcePreprocessor_gates_polynomiallyBounded n t targetN targetT seed hN hT hn ht htargetN htargetT)
    (polynomiallyBounded_mul (polynomiallyBounded_const 3)
      (EncodedIOCircuitEnvelope.descriptionBits_polynomiallyBounded targetN targetT htargetN htargetT))
  exact ⟨clock, control, fun lam => ⟨(h lam).1, fun code => by
    simpa only [sourcePreprocessor_eval] using (h lam).2 code.serialize.bits⟩⟩

include hn ht htargetN htargetT in
theorem gcPreprocessor_family_implementation :
    ∃ clock control : Monomial, ∀ lam,
      (ConcreteFramedVerifierTM2.controlBits
        (gcPreprocessor (seed lam) (hN lam) (hT lam))).length ≤ control.eval lam ∧
      ∀ code : Fin 3 → Code (n lam+2) (t lam),
        Nonempty (Turing.TM2OutputsInTime
          (NandTM2Framing.circuitMachine (gcPreprocessor (seed lam) (hN lam) (hT lam)))
          (List.ofFn (EncodedSourceIOPins.codeVectorBits code))
          (some (List.ofFn (EncodedSourceIOPins.codeVectorBits
            (gcCode (seed lam) (hN lam) (hT lam) code)))) (clock.eval lam)) := by
  obtain ⟨clock, control, h⟩ := exists_polynomial_family_implementation
    (fun lam => gcPreprocessor (seed lam) (hN lam) (hT lam))
    (polynomiallyBounded_mul (polynomiallyBounded_const 3)
      (EncodedSourceIOPins.generator_input_polynomiallyBounded n t hn ht))
    (gcPreprocessor_gates_polynomiallyBounded n t targetN targetT seed hN hT hn ht htargetN htargetT)
    (polynomiallyBounded_mul (polynomiallyBounded_const 3)
      (EncodedIOCircuitEnvelope.descriptionBits_polynomiallyBounded targetN targetT htargetN htargetT))
  exact ⟨clock, control, fun lam => ⟨(h lam).1, fun code => by
    simpa only [gcPreprocessor_eval] using (h lam).2 (EncodedSourceIOPins.codeVectorBits code)⟩⟩

include hn ht htargetN htargetT in
theorem sourceProgram_polynomialFamily {nativeOutput localOutput : Nat → Nat}
    (native : ClassicalOracleBackend.Family (fun lam => 3*descriptionBits (targetN lam) (targetT lam)) nativeOutput)
    (post : ∀ lam, Circuit (nativeOutput lam) (localOutput lam))
    (hnative : ClassicalOracleBackend.PolynomialFamily native)
    (houtput : PolynomiallyBounded localOutput)
    (hpost : PolynomiallyBounded (fun lam => (post lam).gates)) :
    ClassicalOracleBackend.PolynomialFamily
      (fun lam => sourceProgram (seed lam) (hN lam) (hT lam) (native lam) (post lam)) :=
  EncodedNativeIOSpecialization.specialize_polynomialFamily native
    (fun lam => sourcePreprocessor (seed lam) (hN lam) (hT lam)) post hnative
    (EncodedSourceIOPins.generator_input_polynomiallyBounded n t hn ht) houtput
    (sourcePreprocessor_gates_polynomiallyBounded n t targetN targetT seed hN hT hn ht htargetN htargetT) hpost

include hn ht htargetN htargetT in
theorem gcProgram_polynomialFamily {nativeOutput localOutput : Nat → Nat}
    (native : ClassicalOracleBackend.Family (fun lam => 3*descriptionBits (targetN lam) (targetT lam)) nativeOutput)
    (post : ∀ lam, Circuit (nativeOutput lam) (localOutput lam))
    (hnative : ClassicalOracleBackend.PolynomialFamily native)
    (houtput : PolynomiallyBounded localOutput)
    (hpost : PolynomiallyBounded (fun lam => (post lam).gates)) :
    ClassicalOracleBackend.PolynomialFamily
      (fun lam => gcProgram (seed lam) (hN lam) (hT lam) (native lam) (post lam)) :=
  EncodedNativeIOSpecialization.specialize_polynomialFamily native
    (fun lam => gcPreprocessor (seed lam) (hN lam) (hT lam)) post hnative
    (polynomiallyBounded_mul (polynomiallyBounded_const 3)
      (EncodedSourceIOPins.generator_input_polynomiallyBounded n t hn ht)) houtput
    (gcPreprocessor_gates_polynomiallyBounded n t targetN targetT seed hN hT hn ht htargetN htargetT) hpost

end Family
end NuSeal.EncodedNativeIOFraming

#print axioms NuSeal.EncodedNativeIOFraming.sourcePreprocessor_gates
#print axioms NuSeal.EncodedNativeIOFraming.native_family_at_role
#print axioms NuSeal.EncodedNativeIOFraming.gcPreprocessor_gates
#print axioms NuSeal.EncodedNativeIOFraming.sourcePreprocessor_gates_polynomiallyBounded
#print axioms NuSeal.EncodedNativeIOFraming.gcPreprocessor_gates_polynomiallyBounded
#print axioms NuSeal.EncodedNativeIOFraming.sourcePreprocessor_family_implementation
#print axioms NuSeal.EncodedNativeIOFraming.gcPreprocessor_family_implementation
#print axioms NuSeal.EncodedNativeIOFraming.sourceProgram_polynomialFamily
#print axioms NuSeal.EncodedNativeIOFraming.gcProgram_polynomialFamily
