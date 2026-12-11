import Theoretical.Transfer.Encoded.EncodedOriginalControllerResourcesSyntax
import Theoretical.Encryption.Encoded.EncodedOriginalPublicT
import Theoretical.Transfer.Encoded.EncodedCommonOracleOriginalResources
import Theoretical.Source.CountVerifierTM2Generated
import Theoretical.Circuits.QuantumOracleBackendFlatDAG

/-!
The actual original public test at its prescribed inverse-polynomial threshold
and sample schedule has polynomial source resources. Finite primitive programs
with one uniform measured-resource envelope then yield a flat finite-gate
implementation. Its law remains explicitly relative to those implementations.
-/
noncomputable section
namespace NuSeal.EncodedOriginalControllerResources
open EncodedOracleDAG EncodedOriginalPayload WrapperResources NandMachineFamilyResources
open InnerMatrixScheme
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

def signature {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N : Nat)
    (r k fg keyWidth codeWidth responseWidth dWidth : Nat) : Signature :=
  sumSignature
    (EncodedOriginalExtraction.querySignature (r := r) (k := k) (fg := fg)
      (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
      (dWidth := dWidth) g N)
    (EncodedExtractionController.hSignature (originalPublicWidth g N keyWidth) dWidth)

/-- This is definitionally the existing public T, with exactly its original
sample count, threshold and confidence parameter. -/
def circuit {s a m r k fg keyWidth codeWidth responseWidth dWidth : Nat}
    {ImageST ImageResponse : Type*} (g : Compiler.EvaluatorGraph s a m) (N : Nat)
    (imageOT : CircuitOT r k fg ImageST ImageResponse) (Ca da : Nat) (hCa : 0<Ca) :
    Circuit (signature g N r k fg keyWidth codeWidth responseWidth dWidth)
      (originalPublicWidth g N keyWidth) 1 :=
  EncodedOriginalPublicT.circuit (keyWidth := keyWidth) (codeWidth := codeWidth)
    (responseWidth := responseWidth) (dWidth := dWidth) g N imageOT
    (inverseThreshold Ca da N) (N+2) (inverseThreshold_pos Ca da N hCa) (by omega)

section Family
variable (s a m r k fg keyWidth codeWidth responseWidth dWidth : Nat → Nat)
  (g : ∀ N, Compiler.EvaluatorGraph (s N) (a N) (m N))
  {ImageST ImageResponse : Nat → Type*}
  (imageOT : ∀ N, CircuitOT (r N) (k N) (fg N) (ImageST N) (ImageResponse N))
  (Ca da : Nat) (hCa : 0<Ca)

local notation "P" => fun N => EncodedCommonOracle.Original.Resources.payloadLength (g N) N
local notation "T" => fun N => circuit (keyWidth := keyWidth N) (codeWidth := codeWidth N)
  (responseWidth := responseWidth N) (dWidth := dWidth N) (g N) N (imageOT N) Ca da hCa

variable (hm : PolynomiallyBounded m) (hr : PolynomiallyBounded r)
  (hk : PolynomiallyBounded k) (hfg : PolynomiallyBounded fg)
  (hkey : PolynomiallyBounded keyWidth) (hcode : PolynomiallyBounded codeWidth)
  (hresponse : PolynomiallyBounded responseWidth) (hd : PolynomiallyBounded dWidth)

include hm hr hk hfg hkey hcode hresponse hd in
/-- Every original T resource is derived. In particular, sample count and
whole-controller efficiency are conclusions, not additional assumptions. -/
theorem source_resources_polynomiallyBounded :
    PolynomiallyBounded (fun N => originalPublicWidth (g N) N (keyWidth N)) ∧
    PolynomiallyBounded (fun N => (T N).program.constants) ∧
    PolynomiallyBounded (fun N => (T N).program.gates) ∧
    PolynomiallyBounded (fun N => (T N).program.calls) ∧
    PolynomiallyBounded (fun N => (T N).program.oracleWires) ∧
    PolynomiallyBounded (fun N => (T N).wires) := by
  let n := CountVerifierTM2Generated.samples s a m P g Ca da
  have hpos := CountVerifierTM2Generated.samples_pos s a m P g Ca da hCa
  have hp : PolynomiallyBounded P :=
    EncodedCommonOracle.Original.Resources.payload_polynomiallyBounded s a m g hm
  have hn : PolynomiallyBounded n :=
    CountVerifierTM2Generated.generated_samples_polynomiallyBounded s a m P g Ca da hCa hm hp
  have hL := generated_witness_polynomiallyBounded s a m g hm
  have hs := polynomiallyBounded_of_le hm (fun N => (evaluator_input_gate_bounds (g N)).1)
  have hi := originalPublicWidth_polynomiallyBounded s a m keyWidth g hs hm hkey
  let prep := fun N => EncodedOriginalPublicPreprocessing.circuit (g N) N (P N) (keyWidth N) (dWidth N)
  let verify := fun N => EncodedOriginalPublicTest.circuit (g N) N (P N) (keyWidth N) (n N) (hpos N)
  have hprep : PolynomiallyBounded (fun N => (prep N).gates) :=
    EncodedOriginalPublicPreprocessing.gates_polynomiallyBounded s a m P keyWidth dWidth g hm
  have hverify : PolynomiallyBounded (fun N => (verify N).gates) :=
    EncodedOriginalPublicTest.gates_polynomiallyBounded s a m P keyWidth n g hm hp hn hpos
  obtain ⟨bound,hbound⟩ := EncodedCommonOracle.Original.Resources.query_family_envelope
    s a m r k fg keyWidth codeWidth responseWidth dWidth g
    hm hr hk hfg hkey hcode hresponse hd imageOT
  let budget := fun N => (ConcreteKEExtraction.L (g N) N+2)*n N*bound.eval N
  have hb : PolynomiallyBounded budget := polynomiallyBounded_mul
    (polynomiallyBounded_mul (polynomiallyBounded_add hL (polynomiallyBounded_const 2)) hn)
    ⟨bound,fun N => Nat.le_refl _⟩
  have hresources (N : Nat) :
      (T N).program.constants ≤ 1+budget N ∧
      (T N).program.gates ≤ (prep N).gates+budget N+(verify N).gates ∧
      (T N).program.calls ≤ 1+budget N ∧
      (T N).program.oracleWires ≤ dWidth N+budget N ∧
      (T N).wires ≤ originalPublicWidth (g N) N (keyWidth N)+(1+budget N)+
        ((prep N).gates+budget N+(verify N).gates)+(dWidth N+budget N) := by
    exact EncodedExtractionController.Resources.onceTest_resources_le (prep N)
      (fun row : Fin (ConcreteKEExtraction.L (g N) N+2) =>
        EncodedCommonOracle.Original.queryCircuit (keyWidth := keyWidth N)
          (codeWidth := codeWidth N) (responseWidth := responseWidth N)
          (g N) N (Nat.clog 2 (P N)) (dWidth N) (imageOT N) (indexedKEQuery row))
      (n N) (verify N) (bound.eval N) (fun row => hbound N (indexedKEQuery row))
  have hc := polynomiallyBounded_add (polynomiallyBounded_const 1) hb
  have hg := polynomiallyBounded_add (polynomiallyBounded_add hprep hb) hverify
  have ho := polynomiallyBounded_add hd hb
  exact ⟨hi, polynomiallyBounded_of_le hc (fun N => (hresources N).1),
    polynomiallyBounded_of_le hg (fun N => (hresources N).2.1),
    polynomiallyBounded_of_le hc (fun N => (hresources N).2.2.1),
    polynomiallyBounded_of_le ho (fun N => (hresources N).2.2.2.1),
    polynomiallyBounded_of_le
      (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add hi hc) hg) ho)
      (fun N => (hresources N).2.2.2.2)⟩

include hm hr hk hfg hkey hcode hresponse hd in
/-- One polynomial simultaneously bounds the original input and every category
of physical source resource, uniformly in the security parameter. -/
theorem source_family_envelope :
    ∃ bound : Monomial, ∀ N,
      originalPublicWidth (g N) N (keyWidth N)+(T N).program.constants+
      (T N).program.gates+(T N).program.calls+(T N).program.oracleWires+
      (T N).wires ≤ bound.eval N := by
  obtain ⟨hi,hc,hg,hcalls,ho,hw⟩ := source_resources_polynomiallyBounded
    s a m r k fg keyWidth codeWidth responseWidth dWidth g imageOT Ca da hCa
    hm hr hk hfg hkey hcode hresponse hd
  exact polynomiallyBounded_add (polynomiallyBounded_add
    (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add hi hc) hg)
      hcalls) ho) hw

variable
  (impl : ∀ N, QuantumOracleBackend.Implementation
    (signature (g N) N (r N) (k N) (fg N) (keyWidth N) (codeWidth N)
      (responseWidth N) (dWidth N)))
  (primitiveBound : Monomial)
  (hprimitive : ∀ N op, (impl N op).measuredResource ≤ primitiveBound.eval N)

include hm hr hk hfg hkey hcode hresponse hd hprimitive in
/-- Primitive pricing is charged at all syntactic sites. A uniform envelope
for the actual primitive programs suffices; the wrapper cost is derived. -/
theorem primitive_cost_polynomiallyBounded :
    PolynomiallyBounded (fun N =>
      (T N).program.oracleCost (fun op => (impl N op).measuredResource)) := by
  have hc := (source_resources_polynomiallyBounded
    s a m r k fg keyWidth codeWidth responseWidth dWidth g imageOT Ca da hCa
    hm hr hk hfg hkey hcode hresponse hd).2.2.2.1
  exact polynomiallyBounded_of_le
    (polynomiallyBounded_mul hc ⟨primitiveBound,fun N => Nat.le_refl _⟩)
    (fun N => EncodedExtractionController.Resources.program_cost_le_calls
      (T N).program (fun op => (impl N op).measuredResource) (primitiveBound.eval N)
      (hprimitive N))

include hm hr hk hfg hkey hcode hresponse hd hprimitive in
/-- The complete original T compiles to an actual polynomial family of flat,
finite instruction lists. The only algorithmic resource hypothesis concerns
the supplied primitive implementations, not the extraction wrapper. -/
theorem flat_polynomialFamily :
    QuantumOracleBackend.PolynomialFamily
      (fun N => QuantumOracleBackend.flatCompile (impl N) (T N)) := by
  obtain ⟨hi,hc,hg,hcalls,_,_⟩ := source_resources_polynomiallyBounded
    s a m r k fg keyWidth codeWidth responseWidth dWidth g imageOT Ca da hCa
    hm hr hk hfg hkey hcode hresponse hd
  exact QuantumOracleBackend.flatCompiled_polynomialFamily impl T hi
    (polynomiallyBounded_const 1) hc hg hcalls
    (primitive_cost_polynomiallyBounded
      s a m r k fg keyWidth codeWidth responseWidth dWidth g imageOT Ca da hCa
      hm hr hk hfg hkey hcode hresponse hd impl primitiveBound hprimitive)

include hm hr hk hfg hkey hcode hresponse hd hprimitive in
/-- Membership is for the actual implementation law. Identifying this with
original cryptographic kernels requires separate primitive-law identities. -/
theorem flat_law_admissible :
    QuantumOracleBackend.NonuniformPolynomialLaw
      (fun N => (T N).eval (QuantumOracleBackend.semantics (impl N))) := by
  obtain ⟨hi,hc,hg,hcalls,_,_⟩ := source_resources_polynomiallyBounded
    s a m r k fg keyWidth codeWidth responseWidth dWidth g imageOT Ca da hCa
    hm hr hk hfg hkey hcode hresponse hd
  exact QuantumOracleBackend.flatCompiled_law_admissible impl T hi
    (polynomiallyBounded_const 1) hc hg hcalls
    (primitive_cost_polynomiallyBounded
      s a m r k fg keyWidth codeWidth responseWidth dWidth g imageOT Ca da hCa
      hm hr hk hfg hkey hcode hresponse hd impl primitiveBound hprimitive)

end Family
end NuSeal.EncodedOriginalControllerResources

#print axioms NuSeal.EncodedOriginalControllerResources.signature
#print axioms NuSeal.EncodedOriginalControllerResources.circuit
#print axioms NuSeal.EncodedOriginalControllerResources.source_resources_polynomiallyBounded
#print axioms NuSeal.EncodedOriginalControllerResources.source_family_envelope
#print axioms NuSeal.EncodedOriginalControllerResources.primitive_cost_polynomiallyBounded
#print axioms NuSeal.EncodedOriginalControllerResources.flat_polynomialFamily
#print axioms NuSeal.EncodedOriginalControllerResources.flat_law_admissible
