import Theoretical.Recovery.EquivalentKeyNativeEncryption

/-! Polynomial measured resources for the complete native public encryption
sampler, derived from the original dimensions and actual primitive programs. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.EquivalentKeyNativeEncryption.Original
open EncodedOracleDAG WrapperResources
open EncodedOriginalPayload hiding Bits
open EncodedOriginalQuantumPrograms
open ClassicalOracleBackend

attribute [local irreducible] InnerMatrixScheme.Generated.config
  InnerMatrixScheme.Config.payloadLength GarblingCircuit.descriptionLength
  KEWitnessEncoding.witnessLength KEStatementEncoding.generatedKappa
  KESelectorCircuit.gateCapacity

section Family
variable {s a m r k fg outerRT outerST keyWidth codeWidth responseWidth : Nat → Nat}
  (g : ∀ N, Compiler.EvaluatorGraph (s N) (a N) (m N))
  (outer : ∀ N, EncodedOTPrograms.Programs (outerRT N) (outerST N) (keyWidth N) (responseWidth N))
  (gcIO : ∀ N, Primitive (descriptorWidth (g N) N (r N) (k N) (fg N)) (codeWidth N))
  {ImageST ImageResponse : Nat → Type*}
  (imageOT : ∀ N, CircuitOT (r N) (k N) (fg N) (ImageST N) (ImageResponse N))
  (hm : PolynomiallyBounded m) (hr : PolynomiallyBounded r)
  (hk : PolynomiallyBounded k) (hfg : PolynomiallyBounded fg)
  (hkey : PolynomiallyBounded keyWidth) (hcode : PolynomiallyBounded codeWidth)
  (hresponse : PolynomiallyBounded responseWidth) (houterST : PolynomiallyBounded outerST)
  (hsender : PolynomiallyBounded (fun N => (outer N).senderCircuit.gates))
  (hgcIO : PolynomialFamily gcIO)

include hm hr hk hfg hkey hcode hresponse houterST hsender hgcIO in
/-- No encryption law, whole-encryption implementation or honest-key
recognizer is an assumption of this resource theorem. -/
theorem primitive_polynomial : PolynomialFamily
    (fun N => primitive (g N) (outer N) (gcIO N) (imageOT N)) := by
  let P := fun N => payloadWidth (g N) N
  let W := fun N => ConcreteKEExtraction.L (g N) N
  let K := fun N => knownWidth (g N) N
  let E := fun N => EncodedKEEncryption.Concrete.endpointCircuit
    (keyWidth := keyWidth N) (codeWidth := codeWidth N) (responseWidth := responseWidth N)
    (g N) N (P N) (imageOT N)
  let impl := fun N => EncodedClassicalOriginalPrograms.encryptionImplementation
    (fresh := freshWidth (g N) N (r N)) (outer N) (gcIO N)
  have hP : PolynomiallyBounded P :=
    EncodedCommonOracle.Original.Resources.payload_polynomiallyBounded s a m g hm
  have hW : PolynomiallyBounded W := generated_witness_polynomiallyBounded s a m g hm
  have hK : PolynomiallyBounded K :=
    EncodedCommonOracle.Original.Resources.known_polynomiallyBounded s a m g hm
  have hp := EncodedCommonOracle.Original.Resources.context_polynomiallyBounded
    s a m keyWidth (fun _ => 0) g hm hkey (polynomiallyBounded_const 0)
  have hT := EncodedCommonOracle.Original.Resources.tape_polynomiallyBounded s a m g hm
  have hM : PolynomiallyBounded (fun N => (publicDescriptionCircuit (g N) N (keyWidth N) 0).gates) := by
    simpa only [publicDescriptionCircuit, contextCircuit_gates, generatedCircuit, repeatedCircuit_gates] using
      (generated_circuit_polynomiallyBounded s a m g hm).2.2
  have hpre : PolynomiallyBounded (fun N => (preprocessing (N := N) (keyWidth := keyWidth N) (g N)).gates) := by
    simpa only [preprocessing, NandArithmetic.Circuit.gates_mapOutput] using
      EncodedOriginalPublicPreprocessing.gates_polynomiallyBounded
        s a m P keyWidth (fun _ => 0) g hm
  have hE : PolynomiallyBounded (fun N => (E N).wires) :=
    EncodedKEEncryption.Concrete.generated_encryption_wire_envelope
      s a m P r k fg keyWidth codeWidth responseWidth g hm hP hr hk hfg hkey hcode hresponse imageOT
  have hconst : PolynomiallyBounded (fun N => (E N).program.constants) :=
    polynomiallyBounded_of_le hE (fun N =>
      (EncodedExtractionController.Resources.program_resources_le_wires (E N).program).1)
  have hgate : PolynomiallyBounded (fun N => (E N).program.gates) :=
    polynomiallyBounded_of_le hE (fun N =>
      (EncodedExtractionController.Resources.program_resources_le_wires (E N).program).2.1)
  have hCipher : PolynomiallyBounded (fun N => cipherWidth (g N) N (r N) (codeWidth N) (responseWidth N)) := by
    have hlabel := polynomiallyBounded_add (polynomiallyBounded_const 1) hr
    have h := polynomiallyBounded_add hcode
      (polynomiallyBounded_add (polynomiallyBounded_mul hK hlabel)
        (polynomiallyBounded_mul (polynomiallyBounded_mul hW hlabel) hresponse))
    simpa only [cipherWidth, EncodedKEEncryption.ciphertextLength, KE.labelBits, W, K] using h
  have hfresh : PolynomiallyBounded (fun N => freshWidth (g N) N (r N)) := by
    have h := polynomiallyBounded_add (polynomiallyBounded_add hW hK)
      (polynomiallyBounded_mul (polynomiallyBounded_add hW hK)
        (polynomiallyBounded_mul (polynomiallyBounded_const 2) hr))
    simpa only [freshWidth, EncodedKEEncryption.freshLength, W, K] using h
  have hfair := EncodedClassicalOriginalPrimitives.fairBits_polynomialFamily _ hfresh
  have hsend : PolynomialFamily (fun N => (outer N).senderClassical) := by
    apply polynomialFamily_of_dimensions _
      (polynomiallyBounded_add hkey (polynomiallyBounded_const 2)) houterST hresponse hsender
  have hcalls : PolynomiallyBounded (fun N => EncodedKEEncryption.calls (W N) (r N)) :=
    polynomiallyBounded_mul hW (polynomiallyBounded_add (polynomiallyBounded_const 1) hr)
  have hcost : PolynomiallyBounded (fun N => (E N).program.oracleCost
      (fun op => measuredResource (impl N op))) := by
    simpa only [E, EncodedKEEncryption.Concrete.endpointCircuit,
      EncodedKEEncryption.encryptionCircuit_oracleCost, impl,
      EncodedClassicalOriginalPrograms.encryptionImplementation, W, P,
      ConcreteKEExtraction.L, ConcreteKEExtraction.layout, KESelectorCircuit.witnessLength,
      CompiledPublicStatement.witnessLength_eq] using
      polynomiallyBounded_add (polynomiallyBounded_add hfair hgcIO)
        (polynomiallyBounded_mul hcalls hsend)
  exact Generic.primitive_polynomial_measured impl
    (fun N => publicDescriptionCircuit (g N) N (keyWidth N) 0)
    (fun N => preprocessing (N := N) (keyWidth := keyWidth N) (g N)) E
    hp hP hCipher hK hT hM hpre hconst hgate hcost

end Family
end NuSeal.EquivalentKeyNativeEncryption.Original

#print axioms NuSeal.EquivalentKeyNativeEncryption.Original.primitive_polynomial
