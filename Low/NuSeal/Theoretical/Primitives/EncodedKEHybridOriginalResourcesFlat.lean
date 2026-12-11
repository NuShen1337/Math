import Theoretical.Primitives.EncodedKEHybridOriginalResources
import Theoretical.Recovery.EncodedOriginalExtraction
import Theoretical.Transfer.Encoded.EncodedOriginalControllerResourcesSyntax
import Theoretical.Circuits.QuantumOracleBackendFlatDAG

/-! Original nonuniform P,d advice yields a physical flat circuit family once
actual legal primitive programs have bounded resources. The resulting law is
explicitly their implementation law; no arbitrary real-kernel premise occurs. -/
noncomputable section
namespace NuSeal.EncodedKEHybrid.Original.Resources
open EncodedOracleDAG EncodedKEEncryption EncodedOriginalPayload WrapperResources
open NandMachineFamilyResources InnerMatrixScheme
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

section Family
variable (s a m r k fg keyWidth codeWidth responseWidth dWidth : Nat → Nat)
  (g : ∀ N, Compiler.EvaluatorGraph (s N) (a N) (m N))
  (hm : PolynomiallyBounded m) (hr : PolynomiallyBounded r) (hk : PolynomiallyBounded k)
  (hfg : PolynomiallyBounded fg) (hkey : PolynomiallyBounded keyWidth)
  (hcode : PolynomiallyBounded codeWidth) (hresponse : PolynomiallyBounded responseWidth)
  (hd : PolynomiallyBounded dWidth)
  {ImageST ImageResponse : Nat → Type*}
  (imageOT : ∀ N, CircuitOT (r N) (k N) (fg N) (ImageST N) (ImageResponse N))
  (p : ∀ N, OriginalPublic (g N) N (keyWidth N))
  (d : ∀ N, EncodedOracleDAG.Bits (dWidth N))
  (impl : ∀ N, QuantumOracleBackend.Implementation
    (EncodedOriginalExtraction.querySignature (r := r N) (k := k N) (fg := fg N)
      (keyWidth := keyWidth N) (codeWidth := codeWidth N) (responseWidth := responseWidth N)
      (dWidth := dWidth N) (g N) N))
  (primitiveBound : Monomial)
  (hprimitive : ∀ N op, (impl N op).measuredResource ≤ primitiveBound.eval N)

local notation "T" => fun N => EncodedKEHybrid.Original.circuit
  (codeWidth := codeWidth N) (responseWidth := responseWidth N)
  (g N) N (imageOT N) (p N) (d N)

include hm hr hk hfg hkey hcode hresponse hd in
/-- Every advice family uses the same derived resource bound, even when its
bit values have no uniform generator. This is the original nonuniform branch. -/
theorem advice_resources_polynomiallyBounded :
    PolynomiallyBounded (fun N => (T N).program.constants) ∧
    PolynomiallyBounded (fun N => (T N).program.gates) ∧
    PolynomiallyBounded (fun N => (T N).program.calls) ∧
    PolynomiallyBounded (fun N => (T N).program.oracleWires) ∧
    PolynomiallyBounded (fun N => (T N).wires) := by
  obtain ⟨bound,hbound⟩ := wire_calls_family_envelope
    s a m r k fg keyWidth codeWidth responseWidth dWidth g
    hm hr hk hfg hkey hcode hresponse hd imageOT
  refine ⟨⟨bound,fun N => ?_⟩,⟨bound,fun N => ?_⟩,⟨bound,fun N => ?_⟩,
    ⟨bound,fun N => ?_⟩,⟨bound,fun N => ?_⟩⟩ <;>
    have h := hbound N (p N) (d N) <;>
    have hw := (T N).program.wire_count <;> dsimp only at h hw ⊢ <;> omega

include hm hr hk hfg hkey hcode hresponse hd hprimitive in
/-- All primitive sites in the actual graph are charged, including sites
whose enable bit is false on a particular input. -/
theorem advice_primitive_cost_polynomiallyBounded :
    PolynomiallyBounded (fun N =>
      (T N).program.oracleCost (fun op => (impl N op).measuredResource)) := by
  have hc := (advice_resources_polynomiallyBounded
    s a m r k fg keyWidth codeWidth responseWidth dWidth g
    hm hr hk hfg hkey hcode hresponse hd imageOT p d).2.2.1
  exact polynomiallyBounded_of_le
    (polynomiallyBounded_mul hc ⟨primitiveBound,fun N => Nat.le_refl _⟩)
    (fun N => EncodedExtractionController.Resources.program_cost_le_calls
      (T N).program (fun op => (impl N op).measuredResource) (primitiveBound.eval N)
      (hprimitive N))

include hm hr hk hfg hkey hcode hresponse hd hprimitive in
/-- Actual flat finite instruction lists, with literals and the full Comp
preprocessor included, have polynomial resources under primitive-only bounds. -/
theorem advice_flat_polynomialFamily :
    QuantumOracleBackend.PolynomialFamily
      (fun N => QuantumOracleBackend.flatCompile (impl N) (T N)) := by
  obtain ⟨hc,hg,hcalls,_,_⟩ := advice_resources_polynomiallyBounded
    s a m r k fg keyWidth codeWidth responseWidth dWidth g
    hm hr hk hfg hkey hcode hresponse hd imageOT p d
  have hi := ciphertext_polynomiallyBounded s a m r codeWidth responseWidth g hm hr hcode hresponse
  exact QuantumOracleBackend.flatCompiled_polynomialFamily impl T hi
    (polynomiallyBounded_const 1) hc hg hcalls
    (advice_primitive_cost_polynomiallyBounded
      s a m r k fg keyWidth codeWidth responseWidth dWidth g
      hm hr hk hfg hkey hcode hresponse hd imageOT p d impl primitiveBound hprimitive)

include hm hr hk hfg hkey hcode hresponse hd hprimitive in
/-- Admissibility refers to supplied legal primitive programs. Identifying
their law with the original kernels remains a separate exact-law obligation. -/
theorem advice_flat_law_admissible :
    QuantumOracleBackend.NonuniformPolynomialLaw
      (fun N => (T N).eval (QuantumOracleBackend.semantics (impl N))) := by
  obtain ⟨hc,hg,hcalls,_,_⟩ := advice_resources_polynomiallyBounded
    s a m r k fg keyWidth codeWidth responseWidth dWidth g
    hm hr hk hfg hkey hcode hresponse hd imageOT p d
  have hi := ciphertext_polynomiallyBounded s a m r codeWidth responseWidth g hm hr hcode hresponse
  exact QuantumOracleBackend.flatCompiled_law_admissible impl T hi
    (polynomiallyBounded_const 1) hc hg hcalls
    (advice_primitive_cost_polynomiallyBounded
      s a m r k fg keyWidth codeWidth responseWidth dWidth g
      hm hr hk hfg hkey hcode hresponse hd imageOT p d impl primitiveBound hprimitive)

end Family
end NuSeal.EncodedKEHybrid.Original.Resources

#print axioms NuSeal.EncodedKEHybrid.Original.Resources.advice_resources_polynomiallyBounded
#print axioms NuSeal.EncodedKEHybrid.Original.Resources.advice_primitive_cost_polynomiallyBounded
#print axioms NuSeal.EncodedKEHybrid.Original.Resources.advice_flat_polynomialFamily
#print axioms NuSeal.EncodedKEHybrid.Original.Resources.advice_flat_law_admissible
