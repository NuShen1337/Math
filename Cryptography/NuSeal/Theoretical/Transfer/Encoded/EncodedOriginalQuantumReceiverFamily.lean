import Theoretical.Transfer.Encoded.EncodedOriginalQuantumReceiver
import Theoretical.Transfer.Encoded.EncodedOriginalQuantumProgramsResources
import Theoretical.Primitives.EncodedReceiverChallengeOriginalResources

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! A total nonuniform receiver family. Below the original domain N ≥ 16,
sourceFamilyLength/sourceFamilyCapacity supply the already defined finite
extension. On valid indices the parameterized graph is exactly the frozen
original receiver graph. All context and receiver resource bounds are derived
from their actual code; only supplied primitive families are assumed bounded. -/
noncomputable section
namespace NuSeal.EncodedOriginalQuantumReceiverFamily
open EncodedOracleDAG WrapperResources NandMachineFamilyResources
open EncodedOriginalPayload hiding Bits
open EncodedOriginalQuantumPrograms
open EncodedReceiverChallengeOriginalContext
set_option maxHeartbeats 500000
set_option maxRecDepth 4000

section Pointwise
variable {s a m r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat}
  (g : Compiler.EvaluatorGraph s a m) (N capacity : Nat) (seed : Fin a)

def contextSignature : Signature :=
  signature a (UniversalNand.descriptionBits (a+2) capacity) s
    (EncodedOriginalPublicGeneration.tapeWidth g N)

def contextCircuit : Circuit (contextSignature g N capacity) 0 (outputWidth g N) :=
  (((Circuit.oracle (σ := contextSignature g N capacity) .uniformPoint).comp
    ((Circuit.ofNand (SourceProgramSerialization.pointGenerator a capacity seed)).comp
      (Circuit.oracle (σ := contextSignature g N capacity) .sourceIO)).keepInput).comp
    ((Circuit.oracle (σ := contextSignature g N capacity) .generationTape).relabel
      (Fin.elim0 : Fin 0 → Fin (a+s))).keepInput).comp
        (Circuit.ofNand (generationCircuit g N))

def contextImplementation
    (sourceIO : QuantumOracleBackend.Primitive (UniversalNand.descriptionBits (a+2) capacity) s) :
    QuantumOracleBackend.Implementation (contextSignature g N capacity)
  | .uniformPoint => QuantumOracleBackend.fairBits a
  | .sourceIO => sourceIO
  | .generationTape => QuantumOracleBackend.fairBits (EncodedOriginalPublicGeneration.tapeWidth g N)

@[simp] theorem contextCircuit_constants : (contextCircuit g N capacity seed).program.constants = 3 := by
  simp [contextCircuit, Circuit.keepInput, Circuit.ofNand]

@[simp] theorem contextCircuit_calls : (contextCircuit g N capacity seed).program.calls = 3 := by
  simp [contextCircuit, Circuit.keepInput, Circuit.ofNand]

@[simp] theorem contextCircuit_gates : (contextCircuit g N capacity seed).program.gates =
    (SourceProgramSerialization.pointGenerator a capacity seed).gates+(generationCircuit g N).gates := by
  simp [contextCircuit, Circuit.keepInput, Circuit.ofNand]
  rfl

@[simp] theorem contextCircuit_primitiveResource
    (sourceIO : QuantumOracleBackend.Primitive (UniversalNand.descriptionBits (a+2) capacity) s) :
    (contextCircuit g N capacity seed).program.oracleCost
      (fun op => (contextImplementation g N capacity sourceIO op).measuredResource) =
      (QuantumOracleBackend.fairBits a).measuredResource+sourceIO.measuredResource+
        (QuantumOracleBackend.fairBits (EncodedOriginalPublicGeneration.tapeWidth g N)).measuredResource := by
  simp [contextCircuit, Circuit.keepInput, Circuit.ofNand, contextImplementation]

variable (p : Programs g N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth)
  (sourceIO : QuantumOracleBackend.Primitive (UniversalNand.descriptionBits (a+2) capacity) s)
  {ImageST ImageResponse : Type*} (imageOT : CircuitOT r k fg ImageST ImageResponse)

/-- This only reindexes the original public input wires. -/
def publicT (a0 : ℚ) (kappa : Nat) (ha : 0<a0) (hk : 0<kappa) :=
  (EncodedOriginalPublicT.circuit (keyWidth := keyWidth) (codeWidth := codeWidth)
    (responseWidth := responseWidth) (dWidth := dWidth) g N imageOT a0 kappa ha hk).relabel
      (EncodedOriginalPublicGeneration.publicOutputCast g N keyWidth)

def implementation := QuantumOracleBackend.sumImplementation
  (QuantumOracleBackend.sumImplementation (contextImplementation g N capacity sourceIO)
    (EncodedReceiverChallenge.honestReceiverImplementation p.outer)) p.implementation

def circuit (j : Fin (CompiledPublicData.length g N))
    (a0 : ℚ) (kappa : Nat) (ha : 0<a0) (hk : 0<kappa) :=
  EncodedReceiverChallenge.circuit (EncodedOriginalPublicGeneration.outputLength g N)
    (CompiledPublicData.length g N) keyWidth (contextCircuit g N capacity seed) j
    (publicT (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
      (dWidth := dWidth) g N imageOT a0 kappa ha hk)

def compileTest (j : Fin (CompiledPublicData.length g N))
    (a0 : ℚ) (kappa : Nat) (ha : 0<a0) (hk : 0<kappa) : QuantumOracleBackend.Primitive keyWidth 1 :=
  QuantumOracleBackend.flatCompile (implementation g N capacity p sourceIO)
    (circuit (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
      (dWidth := dWidth) g N capacity seed imageOT j a0 kappa ha hk)

end Pointwise

attribute [local irreducible] QuantumOracleBackend.flatCompile

/-- At every valid original parameter, the finite program is literally the
same flat compile, including its raw source program and all original wires. -/
theorem compileTest_original (N : Nat) (hN : 16 ≤ N)
    {s m r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat}
    (g : Compiler.EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)
    (p : Programs g N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth)
    (sourceIO : QuantumOracleBackend.Primitive (SourcePaddingCircuit.originalDescriptorLength N hN) s)
    {ImageST ImageResponse : Type*} (imageOT : CircuitOT r k fg ImageST ImageResponse)
    (j : Fin (CompiledPublicData.length g N))
    (a0 : ℚ) (kappa : Nat) (ha : 0<a0) (hk : 0<kappa) :
    compileTest g N (SourcePaddingCircuit.originalCapacity N hN)
      ⟨0,SourceProgramSerialization.originalLength_pos N hN⟩ p sourceIO imageOT j a0 kappa ha hk =
      EncodedOriginalQuantumReceiver.compileTest N hN g p sourceIO imageOT j a0 kappa ha hk := by
  unfold compileTest EncodedOriginalQuantumReceiver.compileTest
  congr 1
  funext op
  rcases op with ((op | op) | op)
  · cases op <;> rfl
  · rfl
  · rfl

section Family
variable {s m r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat → Nat}
  (g : ∀ N, Compiler.EvaluatorGraph (s N) (SourceProgramSerialization.sourceFamilyLength N) (m N))
  (p : ∀ N, Programs (g N) N (r N) (k N) (fg N) (outerRT N) (outerST N)
    (keyWidth N) (codeWidth N) (responseWidth N) (dWidth N))
  (sourceIO : ∀ N, QuantumOracleBackend.Primitive
    (UniversalNand.descriptionBits (SourceProgramSerialization.sourceFamilyLength N+2)
      (SourceProgramSerialization.sourceFamilyCapacity N)) (s N))
  (hm : PolynomiallyBounded m) (hr : PolynomiallyBounded r)
  (hk : PolynomiallyBounded k) (hfg : PolynomiallyBounded fg)
  (houterRT : PolynomiallyBounded outerRT) (houterST : PolynomiallyBounded outerST)
  (hkey : PolynomiallyBounded keyWidth) (hcode : PolynomiallyBounded codeWidth)
  (hresponse : PolynomiallyBounded responseWidth) (hd : PolynomiallyBounded dWidth)
  (hfirst : PolynomiallyBounded (fun N => (p N).outer.firstCircuit.gates))
  (hsender : PolynomiallyBounded (fun N => (p N).outer.senderCircuit.gates))
  (hsourceIO : QuantumOracleBackend.PolynomialFamily sourceIO)
  (hgcIO : QuantumOracleBackend.PolynomialFamily (fun N => (p N).gcIO))
  (hH : QuantumOracleBackend.PolynomialFamily (fun N => (p N).adversary))
  (hfresh : QuantumOracleBackend.PolynomialFamily (fun N => (p N).fresh))
  {ImageST ImageResponse : Nat → Type*}
  (imageOT : ∀ N, CircuitOT (r N) (k N) (fg N) (ImageST N) (ImageResponse N))
  (j : ∀ N, Fin (CompiledPublicData.length (g N) N))
  (Ca da : Nat) (hCa : 0<Ca)

/-- Total actual finite program family with the explicit finite source extension. -/
def family (N : Nat) : QuantumOracleBackend.Primitive (keyWidth N) 1 :=
  compileTest (g N) N (SourceProgramSerialization.sourceFamilyCapacity N)
    (SourceProgramSerialization.sourceFamilySeed N) (p N) (sourceIO N) (imageOT N) (j N)
    (inverseThreshold Ca da N) (N+2) (inverseThreshold_pos Ca da N hCa) (by omega)

include hm hr hk hfg houterRT houterST hkey hcode hresponse hd hfirst hsender hsourceIO hgcIO hH hfresh in
/-- The complete receiver distinguisher is polynomial from measured bounds on
its supplied source, gcIO, H, fresh programs and actual honest OT code. -/
theorem family_polynomial : QuantumOracleBackend.PolynomialFamily (family g p sourceIO imageOT j Ca da hCa) := by
  let C := fun N => contextCircuit (g N) N (SourceProgramSerialization.sourceFamilyCapacity N)
    (SourceProgramSerialization.sourceFamilySeed N)
  let T := fun N => publicT (keyWidth := keyWidth N) (codeWidth := codeWidth N)
    (responseWidth := responseWidth N) (dWidth := dWidth N) (g N) N (imageOT N)
    (inverseThreshold Ca da N) (N+2) (inverseThreshold_pos Ca da N hCa) (by omega)
  let ctx := fun N => contextImplementation (g N) N
    (SourceProgramSerialization.sourceFamilyCapacity N) (sourceIO N)
  let recv := fun N => EncodedReceiverChallenge.honestReceiverImplementation (p N).outer
  let test := fun N => (p N).implementation
  have hL := generated_witness_polynomiallyBounded s SourceProgramSerialization.sourceFamilyLength m g hm
  have hcC : PolynomiallyBounded (fun N => (C N).program.constants) := by
    simpa only [C,contextCircuit_constants] using polynomiallyBounded_const 3
  have hcallsC : PolynomiallyBounded (fun N => (C N).program.calls) := by
    simpa only [C,contextCircuit_calls] using polynomiallyBounded_const 3
  have hpoint : PolynomiallyBounded (fun N =>
      (SourceProgramSerialization.pointGenerator (SourceProgramSerialization.sourceFamilyLength N)
        (SourceProgramSerialization.sourceFamilyCapacity N)
        (SourceProgramSerialization.sourceFamilySeed N)).gates) := by
    exact polynomiallyBounded_of_le
      (polynomiallyBounded_add (polynomiallyBounded_const 3)
        (polynomiallyBounded_mul
          (SourceProgramSerialization.point_descriptionBits_polynomiallyBounded _ _
            SourceProgramSerialization.sourceFamilyLength_polynomiallyBounded
            SourceProgramSerialization.sourceFamilyCapacity_polynomiallyBounded)
          (SourceProgramSerialization.point_selectorBound_polynomiallyBounded _
            SourceProgramSerialization.sourceFamilyLength_polynomiallyBounded)))
      (fun N => SourceProgramSerialization.pointGenerator_gates_le _ _ _)
  have hgC : PolynomiallyBounded (fun N => (C N).program.gates) := by
    simpa only [C,contextCircuit_gates] using polynomiallyBounded_add hpoint
      (generationCircuit_gates_polynomiallyBounded s SourceProgramSerialization.sourceFamilyLength m g hm)
  have hcostC : PolynomiallyBounded (fun N =>
      (C N).program.oracleCost (fun op => (ctx N op).measuredResource)) := by
    simpa only [C,ctx,contextCircuit_primitiveResource] using
      polynomiallyBounded_add (polynomiallyBounded_add
        (QuantumOracleBackend.fairBits_polynomialFamily _
          SourceProgramSerialization.sourceFamilyLength_polynomiallyBounded) hsourceIO)
        (QuantumOracleBackend.fairBits_polynomialFamily _
          (EncodedOriginalPublicGeneration.tape_polynomiallyBounded
            s SourceProgramSerialization.sourceFamilyLength m g hm))
  have hrecv := EncodedReceiverChallenge.honestReceiverImplementation_polynomialResource
    (fun N => (p N).outer) houterRT hkey hfirst
  obtain ⟨_,hcT,hgT,hcallsT,_,_⟩ :=
    EncodedOriginalControllerResources.source_resources_polynomiallyBounded
      s SourceProgramSerialization.sourceFamilyLength m r k fg keyWidth codeWidth responseWidth dWidth
      g imageOT Ca da hCa hm hr hk hfg hkey hcode hresponse hd
  obtain ⟨bound,hbound⟩ := Programs.implementation_family_envelope
    p hm hr houterST hkey hresponse hsender hgcIO hH hfresh
  have hcostT := EncodedOriginalControllerResources.primitive_cost_polynomiallyBounded
    s SourceProgramSerialization.sourceFamilyLength m r k fg keyWidth codeWidth responseWidth dWidth
    g imageOT Ca da hCa hm hr hk hfg hkey hcode hresponse hd test bound hbound
  have hcT' : PolynomiallyBounded (fun N => (T N).program.constants) := by
    simpa only [T,publicT,Circuit.constants_relabel,EncodedOriginalControllerResources.circuit] using hcT
  have hgT' : PolynomiallyBounded (fun N => (T N).program.gates) := by
    simpa only [T,publicT,Circuit.gates_relabel,EncodedOriginalControllerResources.circuit] using hgT
  have hcallsT' : PolynomiallyBounded (fun N => (T N).program.calls) := by
    simpa only [T,publicT,Circuit.calls_relabel,EncodedOriginalControllerResources.circuit] using hcallsT
  have hcostT' : PolynomiallyBounded (fun N =>
      (T N).program.oracleCost (fun op => (test N op).measuredResource)) := by
    simpa only [T,publicT,Circuit.oracleCost_relabel,EncodedOriginalControllerResources.circuit] using hcostT
  exact EncodedReceiverChallenge.circuit_quantum_polynomialFamily
    C j T ctx recv test hL hkey hcC hgC hcallsC hcT' hgT' hcallsT' hcostC hrecv hcostT' 

end Family
end NuSeal.EncodedOriginalQuantumReceiverFamily

#print axioms NuSeal.EncodedOriginalQuantumReceiverFamily.contextSignature
#print axioms NuSeal.EncodedOriginalQuantumReceiverFamily.contextCircuit
#print axioms NuSeal.EncodedOriginalQuantumReceiverFamily.contextImplementation
#print axioms NuSeal.EncodedOriginalQuantumReceiverFamily.contextCircuit_constants
#print axioms NuSeal.EncodedOriginalQuantumReceiverFamily.contextCircuit_calls
#print axioms NuSeal.EncodedOriginalQuantumReceiverFamily.contextCircuit_gates
#print axioms NuSeal.EncodedOriginalQuantumReceiverFamily.contextCircuit_primitiveResource
#print axioms NuSeal.EncodedOriginalQuantumReceiverFamily.publicT
#print axioms NuSeal.EncodedOriginalQuantumReceiverFamily.implementation
#print axioms NuSeal.EncodedOriginalQuantumReceiverFamily.circuit
#print axioms NuSeal.EncodedOriginalQuantumReceiverFamily.compileTest
#print axioms NuSeal.EncodedOriginalQuantumReceiverFamily.compileTest_original
#print axioms NuSeal.EncodedOriginalQuantumReceiverFamily.family
#print axioms NuSeal.EncodedOriginalQuantumReceiverFamily.family_polynomial
