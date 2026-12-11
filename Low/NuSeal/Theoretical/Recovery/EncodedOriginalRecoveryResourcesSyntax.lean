import Theoretical.Recovery.EncodedOriginalRecoveryResourcesWitness
import Theoretical.Recovery.EncodedOriginalRecoveryIsolation
import Theoretical.Source.SourceProgramSerializationSourceMachineOriginal
import Theoretical.Transfer.Quantum.QuantumOracleBackendFlatBudget

/-! Component-only arithmetic envelopes for original recovery construction. -/
noncomputable section
namespace NuSeal.EncodedOriginalRecoveryResources
open EncodedOracleDAG EncodedOriginalPayload WrapperResources NandMachineFamilyResources
open EncodedOriginalQuantumPrograms SourceProgramSerialization
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

/-- Shape-preserving transport changes only the secret-width index. -/
def castGraph {s a b m : Nat} (h : a=b) (g : Compiler.EvaluatorGraph s a m) :
    Compiler.EvaluatorGraph s b m := h ▸ g

def castPrograms {s a b m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat}
    (h : a=b) {g : Compiler.EvaluatorGraph s a m}
    (p : Programs g N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth) :
    Programs (castGraph h g) N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth := by
  cases h
  exact p

/-- Total arithmetic version of the actual trial's syntactic operation count. -/
def syntaxBudgetAt {s a m r k fg keyWidth codeWidth responseWidth dWidth : Nat}
    {ImageST ImageResponse : Type*} (g : Compiler.EvaluatorGraph s a m) (N : Nat)
    (imageOT : CircuitOT r k fg ImageST ImageResponse) (a0 : ℚ) (ha : 0<a0)
    (generatorGates : Nat) : Nat :=
  let B := EncodedOriginalRecoveryWitness.rebuildCircuit (keyWidth := keyWidth)
    (codeWidth := codeWidth) (responseWidth := responseWidth) (dWidth := dWidth)
    g N imageOT a0 (N+2) ha (by omega)
  2+B.program.constants+(generatorGates+B.program.gates)+(2+B.program.calls)

/-- Only actual primitive programs enter this envelope. -/
def primitiveBudgetAt {s a m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat}
    {g : Compiler.EvaluatorGraph s a m}
    (p : Programs g N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth)
    (isolationWidth sourceCost : Nat) : Nat :=
  (QuantumOracleBackend.fairBits isolationWidth).measuredResource+sourceCost+
  (QuantumOracleBackend.fairBits (EncodedOriginalPublicGeneration.tapeWidth g N)).measuredResource+
  p.outer.receiverFirstQuantum.measuredResource+p.primitiveBudget

@[simp] theorem syntaxBudgetAt_cast {s a b m r k fg keyWidth codeWidth responseWidth dWidth : Nat}
    {ImageST ImageResponse : Type*} (h : a=b) (g : Compiler.EvaluatorGraph s a m) (N : Nat)
    (imageOT : CircuitOT r k fg ImageST ImageResponse) (a0 : ℚ) (ha : 0<a0)
    (generatorGates : Nat) :
    syntaxBudgetAt (keyWidth := keyWidth) (codeWidth := codeWidth)
      (responseWidth := responseWidth) (dWidth := dWidth)
      (castGraph h g) N imageOT a0 ha generatorGates =
    syntaxBudgetAt (keyWidth := keyWidth) (codeWidth := codeWidth)
      (responseWidth := responseWidth) (dWidth := dWidth) g N imageOT a0 ha generatorGates := by
  cases h
  rfl

@[simp] theorem primitiveBudgetAt_cast
    {s a b m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat}
    (h : a=b) {g : Compiler.EvaluatorGraph s a m}
    (p : Programs g N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth)
    (isolationWidth sourceCost : Nat) :
    primitiveBudgetAt (castPrograms h p) isolationWidth sourceCost =
      primitiveBudgetAt p isolationWidth sourceCost := by
  cases h
  rfl

@[simp] theorem originalPublicWidth_cast {s a b m : Nat} (h : a=b)
    (g : Compiler.EvaluatorGraph s a m) (N keyWidth : Nat) :
    originalPublicWidth (castGraph h g) N keyWidth = originalPublicWidth g N keyWidth := by
  cases h
  rfl

@[simp] theorem witnessLength_cast {s a b m : Nat} (h : a=b)
    (g : Compiler.EvaluatorGraph s a m) (N : Nat) :
    ConcreteKEExtraction.L (castGraph h g) N = ConcreteKEExtraction.L g N := by
  cases h
  rfl

/-- Original source assembly is real NAND syntax, including full affine data. -/
def sourceGates {N : Nat} (hN : 16≤N) : Nat :=
  (SourceProgramSerialization.compactSourceGenerator (N^2) 256 (N^2)
    (generatedSourceParameters N hN).radius (generatedSourceParameters N hN).scale).gates

def familySourceLength (N : Nat) : Nat :=
  SourceEncoding.bitLength (N^2) 256 (sourceFamilyRadius N)
def familySourceDescriptor (N : Nat) : Nat :=
  SourcePaddingCircuit.descriptorLength (N^2) 256 (N^2) (sourceFamilyRadius N)
def familySourceGates (N : Nat) : Nat :=
  (compactSourceGenerator (N^2) 256 (N^2) (sourceFamilyRadius N) (sourceFamilyScale N)).gates

theorem familySourceLength_eq (N : Nat) (hN : 16≤N) :
    familySourceLength N = SourcePaddingCircuit.originalLength N hN := by
  simp [familySourceLength,SourcePaddingCircuit.originalLength,sourceFamilyRadius,hN]
theorem familySourceDescriptor_eq (N : Nat) (hN : 16≤N) :
    familySourceDescriptor N = SourcePaddingCircuit.originalDescriptorLength N hN := by
  simp [familySourceDescriptor,SourcePaddingCircuit.originalDescriptorLength,sourceFamilyRadius,hN]
theorem familySourceGates_eq (N : Nat) (hN : 16≤N) :
    familySourceGates N = sourceGates hN := by
  have hb : sourceFamilyRadius N = (generatedSourceParameters N hN).radius := by
    unfold sourceFamilyRadius
    exact dite_eq_left hN
  have hf : sourceFamilyScale N = (generatedSourceParameters N hN).scale := by
    unfold sourceFamilyScale
    exact dite_eq_left hN
  unfold familySourceGates sourceGates
  rw [hb,hf]

theorem familySourceLength_polynomiallyBounded : PolynomiallyBounded familySourceLength :=
  source_wordLength_polynomiallyBounded (fun N => N^2) (fun _ => 256) sourceFamilyRadius
    sourceRows_polynomiallyBounded (polynomiallyBounded_const 256)
    sourceFamilyMagnitude_polynomiallyBounded

theorem familySourceGates_polynomiallyBounded : PolynomiallyBounded familySourceGates :=
  compactSourceGenerator_gates_polynomiallyBounded (fun N => N^2) (fun _ => 256)
    (fun N => N^2) sourceFamilyRadius sourceFamilyScale
    sourceRows_polynomiallyBounded (polynomiallyBounded_const 256)
    sourceRows_polynomiallyBounded sourceFamilyMagnitude_polynomiallyBounded

theorem isolationTape_polynomiallyBounded (ell : Nat → Nat) (he : PolynomiallyBounded ell) :
    PolynomiallyBounded (fun N => EncodedOriginalRecoveryIsolation.tapeWidth (ell N)) := by
  apply polynomiallyBounded_of_le (g := fun N => 2*(ell N+1)*ell N+4*ell N+3)
  · exact polynomiallyBounded_add (polynomiallyBounded_add
      (polynomiallyBounded_mul (polynomiallyBounded_mul (polynomiallyBounded_const 2)
        (polynomiallyBounded_add he (polynomiallyBounded_const 1))) he)
      (polynomiallyBounded_mul (polynomiallyBounded_const 4) he)) (polynomiallyBounded_const 3)
  · exact fun N => EncodedOriginalRecoveryIsolation.tapeWidth_le (ell N)

/-- Index-only transport leaves every actual instruction and measured byte unchanged. -/
def castPrimitiveInput {a b s : Nat} (h : a=b) (p : QuantumOracleBackend.Primitive a s) :
    QuantumOracleBackend.Primitive b s := h ▸ p
@[simp] theorem castPrimitiveInput_measuredResource {a b s : Nat}
    (h : a=b) (p : QuantumOracleBackend.Primitive a s) :
    (castPrimitiveInput h p).measuredResource = p.measuredResource := by cases h; rfl

section Family
variable {s m r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat → Nat}
  (g : ∀ N, Compiler.EvaluatorGraph (s N) (familySourceLength N) (m N))
  (p : ∀ N, Programs (g N) N (r N) (k N) (fg N) (outerRT N) (outerST N)
    (keyWidth N) (codeWidth N) (responseWidth N) (dWidth N))
  (source : ∀ N, QuantumOracleBackend.Primitive (familySourceDescriptor N) (s N))
  {ImageST ImageResponse : Nat → Type*}
  (imageOT : ∀ N, CircuitOT (r N) (k N) (fg N) (ImageST N) (ImageResponse N))
  (Ca da Ce de : Nat) (hCa : 0<Ca) (hCe : 0<Ce)
  (hm : PolynomiallyBounded m) (hr : PolynomiallyBounded r)
  (hk : PolynomiallyBounded k) (hfg : PolynomiallyBounded fg)
  (houterRT : PolynomiallyBounded outerRT) (houterST : PolynomiallyBounded outerST)
  (hkey : PolynomiallyBounded keyWidth) (hcode : PolynomiallyBounded codeWidth)
  (hresponse : PolynomiallyBounded responseWidth) (hd : PolynomiallyBounded dWidth)
  (hfirst : PolynomiallyBounded (fun N => (p N).outer.firstCircuit.gates))
  (hsender : PolynomiallyBounded (fun N => (p N).outer.senderCircuit.gates))
  (hgcIO : QuantumOracleBackend.PolynomialFamily (fun N => (p N).gcIO))
  (hH : QuantumOracleBackend.PolynomialFamily (fun N => (p N).adversary))
  (hfresh : QuantumOracleBackend.PolynomialFamily (fun N => (p N).fresh))
  (hsource : QuantumOracleBackend.PolynomialFamily source)

include hm hr hk hfg hkey hcode hresponse hd in
theorem familyTrialSyntax_polynomiallyBounded :
    PolynomiallyBounded (fun N => syntaxBudgetAt (keyWidth := keyWidth N)
      (codeWidth := codeWidth N) (responseWidth := responseWidth N) (dWidth := dWidth N)
      (g N) N (imageOT N) (inverseThreshold Ca da N)
      (inverseThreshold_pos Ca da N hCa) (familySourceGates N)) := by
  obtain ⟨hc,hg,hq,_⟩ := rebuild_polynomiallyBounded
    s familySourceLength m r k fg keyWidth codeWidth responseWidth dWidth g imageOT
    Ca da hCa hm hr hk hfg hkey hcode hresponse hd
  exact polynomiallyBounded_add
    (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_const 2) hc)
      (polynomiallyBounded_add familySourceGates_polynomiallyBounded hg))
    (polynomiallyBounded_add (polynomiallyBounded_const 2) hq)

include hm hr houterRT houterST hkey hresponse hfirst hsender hgcIO hH hfresh hsource in
theorem familyTrialPrimitive_polynomiallyBounded :
    PolynomiallyBounded (fun N => primitiveBudgetAt (p N)
      (EncodedOriginalRecoveryIsolation.tapeWidth (familySourceLength N))
      (source N).measuredResource) := by
  have hi := QuantumOracleBackend.fairBits_polynomialFamily _
    (isolationTape_polynomiallyBounded familySourceLength familySourceLength_polynomiallyBounded)
  have ht := QuantumOracleBackend.fairBits_polynomialFamily _
    (EncodedOriginalPublicGeneration.tape_polynomiallyBounded s familySourceLength m g hm)
  have hf := EncodedOTPrograms.Programs.receiverFirstQuantum_polynomialFamily
    (fun N => (p N).outer) houterRT hkey hfirst
  have hp := Programs.primitiveBudget_polynomiallyBounded
    p hm hr houterST hkey hresponse hsender hgcIO hH hfresh
  exact polynomiallyBounded_add (polynomiallyBounded_add
    (polynomiallyBounded_add (polynomiallyBounded_add hi hsource) ht) hf) hp

include hm hkey in
theorem familyTrialOutput_polynomiallyBounded :
    PolynomiallyBounded (fun N => compactSourceDataLength (N^2) (N^2) (familySourceLength N)+
      (originalPublicWidth (g N) N (keyWidth N)+ConcreteKEExtraction.L (g N) N)) := by
  have hs := polynomiallyBounded_of_le hm (fun N => (evaluator_input_gate_bounds (g N)).1)
  exact polynomiallyBounded_add
    (compactSourceDataLength_polynomiallyBounded (fun N => N^2) (fun N => N^2)
      familySourceLength sourceRows_polynomiallyBounded sourceRows_polynomiallyBounded
      familySourceLength_polynomiallyBounded)
    (polynomiallyBounded_add
      (originalPublicWidth_polynomiallyBounded s familySourceLength m keyWidth g hs hm hkey)
      (generated_witness_polynomiallyBounded s familySourceLength m g hm))

end Family
end NuSeal.EncodedOriginalRecoveryResources

#print axioms NuSeal.EncodedOriginalRecoveryResources.familySourceLength
#print axioms NuSeal.EncodedOriginalRecoveryResources.familySourceDescriptor
#print axioms NuSeal.EncodedOriginalRecoveryResources.familySourceGates
#print axioms NuSeal.EncodedOriginalRecoveryResources.familySourceLength_eq
#print axioms NuSeal.EncodedOriginalRecoveryResources.familySourceDescriptor_eq
#print axioms NuSeal.EncodedOriginalRecoveryResources.familySourceGates_eq
#print axioms NuSeal.EncodedOriginalRecoveryResources.familySourceLength_polynomiallyBounded
#print axioms NuSeal.EncodedOriginalRecoveryResources.familySourceGates_polynomiallyBounded
#print axioms NuSeal.EncodedOriginalRecoveryResources.isolationTape_polynomiallyBounded
#print axioms NuSeal.EncodedOriginalRecoveryResources.castPrimitiveInput
#print axioms NuSeal.EncodedOriginalRecoveryResources.castPrimitiveInput_measuredResource
#print axioms NuSeal.EncodedOriginalRecoveryResources.familyTrialSyntax_polynomiallyBounded
#print axioms NuSeal.EncodedOriginalRecoveryResources.familyTrialPrimitive_polynomiallyBounded
#print axioms NuSeal.EncodedOriginalRecoveryResources.familyTrialOutput_polynomiallyBounded
#print axioms NuSeal.EncodedOriginalRecoveryResources.castGraph
#print axioms NuSeal.EncodedOriginalRecoveryResources.castPrograms
#print axioms NuSeal.EncodedOriginalRecoveryResources.syntaxBudgetAt
#print axioms NuSeal.EncodedOriginalRecoveryResources.primitiveBudgetAt
#print axioms NuSeal.EncodedOriginalRecoveryResources.syntaxBudgetAt_cast
#print axioms NuSeal.EncodedOriginalRecoveryResources.primitiveBudgetAt_cast
#print axioms NuSeal.EncodedOriginalRecoveryResources.originalPublicWidth_cast
#print axioms NuSeal.EncodedOriginalRecoveryResources.witnessLength_cast

#print axioms NuSeal.EncodedOriginalRecoveryResources.sourceGates
