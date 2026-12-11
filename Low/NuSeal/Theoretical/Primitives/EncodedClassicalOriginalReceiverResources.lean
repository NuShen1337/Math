import Theoretical.Primitives.EncodedClassicalOriginalReceiver
import Theoretical.Transfer.Classical.EncodedClassicalOriginalProgramsResources

/-! Actual classical receiver-wrapper resources. The entire public generation,
source descriptor circuit, receiver challenge insertion and original public T
are charged. Only the supplied honest/attack primitive families are resource
premises; no whole receiver implementation or admission is assumed. -/
noncomputable section
namespace NuSeal.EncodedClassicalOriginalReceiver
open EncodedOracleDAG WrapperResources NandMachineFamilyResources
open EncodedClassicalOriginalPrograms EncodedClassicalOriginalPrimitives
open EncodedOriginalQuantumPrograms hiding Programs encryptionImplementation hImplementation
open EncodedReceiverChallengeOriginalContext
open EncodedOriginalPayload hiding Bits
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

section Family
variable {s m r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat → Nat}
  (g : ∀ N, Compiler.EvaluatorGraph (s N) (SourceProgramSerialization.sourceFamilyLength N) (m N))
  (p : ∀ N, Programs (g N) N (r N) (k N) (fg N) (outerRT N) (outerST N)
    (keyWidth N) (codeWidth N) (responseWidth N) (dWidth N))
  (sourceIO : ∀ N, ClassicalOracleBackend.Primitive
    (UniversalNand.descriptionBits (SourceProgramSerialization.sourceFamilyLength N+2)
      (SourceProgramSerialization.sourceFamilyCapacity N)) (s N))
  (hm : PolynomiallyBounded m) (hr : PolynomiallyBounded r)
  (hk : PolynomiallyBounded k) (hfg : PolynomiallyBounded fg)
  (houterRT : PolynomiallyBounded outerRT) (houterST : PolynomiallyBounded outerST)
  (hkey : PolynomiallyBounded keyWidth) (hcode : PolynomiallyBounded codeWidth)
  (hresponse : PolynomiallyBounded responseWidth) (hd : PolynomiallyBounded dWidth)
  (hfirst : PolynomiallyBounded (fun N => (p N).outer.firstCircuit.gates))
  (hsender : PolynomiallyBounded (fun N => (p N).outer.senderCircuit.gates))
  (hsourceIO : ClassicalOracleBackend.PolynomialFamily sourceIO)
  (hgcIO : ClassicalOracleBackend.PolynomialFamily (fun N => (p N).gcIO))
  (hH : ClassicalOracleBackend.PolynomialFamily (fun N => (p N).adversary))
  (hfresh : ClassicalOracleBackend.PolynomialFamily (fun N => (p N).fresh))
  {ImageST ImageResponse : Nat → Type*}
  (imageOT : ∀ N, CircuitOT (r N) (k N) (fg N) (ImageST N) (ImageResponse N))
  (j : ∀ N, Fin (CompiledPublicData.length (g N) N))
  (Ca da : Nat) (hCa : 0<Ca)

/-- The complete total family retains the standard extension below N=16. -/
def family (N : Nat) : ClassicalOracleBackend.Primitive (keyWidth N) 1 :=
  compileTest (g N) N (SourceProgramSerialization.sourceFamilyCapacity N) (p N) (sourceIO N)
    (SourceProgramSerialization.sourceFamilySeed N) (imageOT N) (j N)
    (inverseThreshold Ca da N) (N+2) (inverseThreshold_pos Ca da N hCa) (by omega)

set_option backward.isDefEq.respectTransparency false in
include hm hr houterRT houterST hkey hresponse hfirst hsender hsourceIO hgcIO hH hfresh in
/-- Every site price is derived from its actual classical primitive. -/
theorem primitive_family_envelope :
    ∃ bound : Monomial, ∀ N op,
      (implementation (g N) N (SourceProgramSerialization.sourceFamilyCapacity N) (p N) (sourceIO N) op).measuredResource
        ≤ bound.eval N := by
  have hpoint := fairBits_polynomialFamily _ SourceProgramSerialization.sourceFamilyLength_polynomiallyBounded
  have htape := fairBits_polynomialFamily _
    (EncodedOriginalPublicGeneration.tape_polynomiallyBounded s SourceProgramSerialization.sourceFamilyLength m g hm)
  have hrecv : ClassicalOracleBackend.PolynomialFamily (fun N => (p N).outer.receiverClassical) := by
    exact ClassicalOracleBackend.polynomialFamily_of_dimensions _
      (polynomiallyBounded_const 1) houterRT hkey hfirst
  obtain ⟨other,hother⟩ := polynomiallyBounded_add
    (polynomiallyBounded_add (polynomiallyBounded_add hpoint hsourceIO) htape) hrecv
  obtain ⟨body,hbody⟩ := EncodedClassicalOriginalPrograms.Programs.implementation_family_envelope
    p hm hr houterST hkey hresponse hsender hgcIO hH hfresh
  refine ⟨other.add body, fun N op => ?_⟩
  have hsum := other.eval_add body N
  have ho := hother N
  dsimp only at ho
  rcases op with ((op | op) | op)
  · cases op <;> simp only [implementation, sumImplementation, contextImplementation,
      ClassicalOracleBackend.Primitive.measuredResource] <;> omega
  · simp only [implementation, sumImplementation, receiverImplementation,
      ClassicalOracleBackend.Primitive.measuredResource]
    omega
  · have hb := hbody N op
    simp only [implementation, sumImplementation]
    omega

set_option maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency false in
include hm hr hk hfg houterRT houterST hkey hcode hresponse hd hfirst hsender hsourceIO hgcIO hH hfresh in
/-- Classical backend closure uses the unchanged receiver DAG counts and the
actual measured classical price of each primitive site. -/
theorem family_polynomial : ClassicalOracleBackend.PolynomialFamily (family g p sourceIO imageOT j Ca da hCa) := by
  let C := fun N => EncodedOriginalQuantumReceiverFamily.contextCircuit (g N) N
    (SourceProgramSerialization.sourceFamilyCapacity N) (SourceProgramSerialization.sourceFamilySeed N)
  let T := fun N => EncodedOriginalQuantumReceiverFamily.publicT (keyWidth := keyWidth N)
    (codeWidth := codeWidth N) (responseWidth := responseWidth N) (dWidth := dWidth N)
    (g N) N (imageOT N) (inverseThreshold Ca da N) (N+2)
    (inverseThreshold_pos Ca da N hCa) (by omega)
  let circuit := fun N => EncodedOriginalQuantumReceiverFamily.circuit
    (keyWidth := keyWidth N) (codeWidth := codeWidth N) (responseWidth := responseWidth N)
    (dWidth := dWidth N) (g N) N (SourceProgramSerialization.sourceFamilyCapacity N)
    (SourceProgramSerialization.sourceFamilySeed N) (imageOT N) (j N)
    (inverseThreshold Ca da N) (N+2) (inverseThreshold_pos Ca da N hCa) (by omega)
  let impl := fun N => implementation (g N) N (SourceProgramSerialization.sourceFamilyCapacity N) (p N) (sourceIO N)
  have hL := generated_witness_polynomiallyBounded s SourceProgramSerialization.sourceFamilyLength m g hm
  have hpoint := SourceProgramSerialization.point_generatorGates_polynomiallyBounded
    SourceProgramSerialization.sourceFamilyLength SourceProgramSerialization.sourceFamilyCapacity
    SourceProgramSerialization.sourceFamilySeed SourceProgramSerialization.sourceFamilyLength_polynomiallyBounded
    SourceProgramSerialization.sourceFamilyCapacity_polynomiallyBounded
  have hgC : PolynomiallyBounded (fun N => (C N).program.gates) := by
    simpa only [C, EncodedOriginalQuantumReceiverFamily.contextCircuit_gates] using polynomiallyBounded_add hpoint
      (generationCircuit_gates_polynomiallyBounded s SourceProgramSerialization.sourceFamilyLength m g hm)
  obtain ⟨_,hcT,hgT,hcallsT,_,_⟩ :=
    EncodedOriginalControllerResources.source_resources_polynomiallyBounded
      s SourceProgramSerialization.sourceFamilyLength m r k fg keyWidth codeWidth responseWidth dWidth
      g imageOT Ca da hCa hm hr hk hfg hkey hcode hresponse hd
  have hcT' : PolynomiallyBounded (fun N => (T N).program.constants) := by
    simpa only [T, EncodedOriginalQuantumReceiverFamily.publicT, Circuit.constants_relabel,
      EncodedOriginalControllerResources.circuit] using hcT
  have hgT' : PolynomiallyBounded (fun N => (T N).program.gates) := by
    simpa only [T, EncodedOriginalQuantumReceiverFamily.publicT, Circuit.gates_relabel,
      EncodedOriginalControllerResources.circuit] using hgT
  have hcallsT' : PolynomiallyBounded (fun N => (T N).program.calls) := by
    simpa only [T, EncodedOriginalQuantumReceiverFamily.publicT, Circuit.calls_relabel,
      EncodedOriginalControllerResources.circuit] using hcallsT
  have hc : PolynomiallyBounded (fun N => (circuit N).program.constants) := by
    simpa only [circuit, EncodedOriginalQuantumReceiverFamily.circuit,
      EncodedReceiverChallenge.circuit_constants, EncodedOriginalQuantumReceiverFamily.contextCircuit_constants] using
      polynomiallyBounded_add
        (polynomiallyBounded_add (polynomiallyBounded_const 3)
          (polynomiallyBounded_mul (polynomiallyBounded_const 2) hL)) hcT'
  have hg : PolynomiallyBounded (fun N => (circuit N).program.gates) := by
    simpa only [circuit, EncodedOriginalQuantumReceiverFamily.circuit, EncodedReceiverChallenge.circuit_gates,
      C, T] using polynomiallyBounded_add
        (polynomiallyBounded_add hgC (polynomiallyBounded_mul (polynomiallyBounded_const 8) hkey)) hgT'
  have hcalls : PolynomiallyBounded (fun N => (circuit N).program.calls) := by
    simpa only [circuit, EncodedOriginalQuantumReceiverFamily.circuit,
      EncodedReceiverChallenge.circuit_calls, EncodedOriginalQuantumReceiverFamily.contextCircuit_calls] using
      polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_const 3) hL) hcallsT'
  obtain ⟨bound,hbound⟩ := primitive_family_envelope g p sourceIO hm hr houterRT houterST
    hkey hresponse hfirst hsender hsourceIO hgcIO hH hfresh
  exact EncodedClassicalOriginalBackendFamilies.compiled_polynomialFamily impl circuit hkey
    (polynomiallyBounded_const 1) hc hg
    (EncodedClassicalOriginalBackendFamilies.oracleCost_polynomiallyBounded circuit
      (fun N op => (impl N op).measuredResource) hcalls bound hbound)

end Family
end NuSeal.EncodedClassicalOriginalReceiver

#print axioms NuSeal.EncodedClassicalOriginalReceiver.family
#print axioms NuSeal.EncodedClassicalOriginalReceiver.primitive_family_envelope
#print axioms NuSeal.EncodedClassicalOriginalReceiver.family_polynomial
