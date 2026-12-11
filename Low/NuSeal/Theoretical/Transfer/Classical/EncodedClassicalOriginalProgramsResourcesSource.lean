import Theoretical.Transfer.Classical.EncodedClassicalOriginalProgramsResources

/-! Resource admission for the original source-iO test includes its actual
public regeneration, honest receiver-first code and all of the public T.
Only actual component program costs and original parameter widths are bounded
as hypotheses; the complete source wrapper bound is derived below. -/
noncomputable section
namespace NuSeal.EncodedClassicalOriginalPrograms.Programs
open EncodedOracleDAG WrapperResources NandMachineFamilyResources
open EncodedClassicalOriginalPrimitives
open EncodedOriginalQuantumPrograms hiding Programs encryptionImplementation hImplementation
open EncodedOriginalPayload hiding Bits
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

section Family
variable {s a m r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat → Nat}
  {g : ∀ N, Compiler.EvaluatorGraph (s N) (a N) (m N)}
  (p : ∀ N, Programs (g N) N (r N) (k N) (fg N) (outerRT N) (outerST N)
    (keyWidth N) (codeWidth N) (responseWidth N) (dWidth N))
  (hm : PolynomiallyBounded m) (hr : PolynomiallyBounded r)
  (hk : PolynomiallyBounded k) (hfg : PolynomiallyBounded fg)
  (houterRT : PolynomiallyBounded outerRT) (houterST : PolynomiallyBounded outerST)
  (hkey : PolynomiallyBounded keyWidth) (hcode : PolynomiallyBounded codeWidth)
  (hresponse : PolynomiallyBounded responseWidth) (hd : PolynomiallyBounded dWidth)
  (hfirst : PolynomiallyBounded (fun N => (p N).outer.firstCircuit.gates))
  (hsender : PolynomiallyBounded (fun N => (p N).outer.senderCircuit.gates))
  (hgcIO : ClassicalOracleBackend.PolynomialFamily (fun N => (p N).gcIO))
  (hH : ClassicalOracleBackend.PolynomialFamily (fun N => (p N).adversary))
  (hfresh : ClassicalOracleBackend.PolynomialFamily (fun N => (p N).fresh))
  {ImageST ImageResponse : Nat → Type*}
  (imageOT : ∀ N, CircuitOT (r N) (k N) (fg N) (ImageST N) (ImageResponse N))
  (Ca da : Nat) (hCa : 0<Ca)

set_option backward.isDefEq.respectTransparency false in
include hm houterRT hkey hfirst in
/-- Both public-regeneration primitive prices are derived from actual sampler
and honest OT programs, including stored instruction literals. -/
theorem sourceImplementation_family_envelope :
    ∃ bound : Monomial, ∀ N op, ((p N).sourceImplementation op).measuredResource ≤ bound.eval N := by
  have htape := EncodedClassicalOriginalPrimitives.fairBits_polynomialFamily _
    (EncodedOriginalPublicGeneration.tape_polynomiallyBounded s a m g hm)
  have hrecv := EncodedClassicalOriginalPrimitives.receiverFirst_polynomialFamily
    (fun N => (p N).outer) houterRT hkey hfirst
  obtain ⟨bound,hbound⟩ := polynomiallyBounded_add htape hrecv
  refine ⟨bound,fun N op => ?_⟩
  have hb := hbound N
  dsimp only at hb
  cases op <;> simp only [sourceImplementation, ClassicalOracleBackend.Primitive.measuredResource] <;> omega

set_option backward.isDefEq.respectTransparency false in
include hm hr hk hfg houterRT houterST hkey hcode hresponse hd hfirst hsender hgcIO hH hfresh in
/-- The complete sourceIOTest is one polynomial family of flat gate programs,
at exactly the threshold and confidence schedule used by the original T. -/
theorem compileSourceTest_polynomialFamily :
    ClassicalOracleBackend.PolynomialFamily (fun N => (p N).compileSourceTest (imageOT N)
      (inverseThreshold Ca da N) (N+2) (inverseThreshold_pos Ca da N hCa) (by omega)) := by
  let T := fun N => EncodedOriginalControllerResources.circuit
    (keyWidth := keyWidth N) (codeWidth := codeWidth N)
    (responseWidth := responseWidth N) (dWidth := dWidth N)
    (g N) N (imageOT N) Ca da hCa
  let C := fun N => EncodedSourceIORegeneration.sourceTest (g N) N (keyWidth N) (T N)
  let impl := fun N => sumImplementation
    (p N).sourceImplementation (p N).implementation
  obtain ⟨hiT,hcT,hgT,hcallsT,_,_⟩ :=
    EncodedOriginalControllerResources.source_resources_polynomiallyBounded
      s a m r k fg keyWidth codeWidth responseWidth dWidth g imageOT Ca da hCa
      hm hr hk hfg hkey hcode hresponse hd
  have hs : PolynomiallyBounded s :=
    polynomiallyBounded_of_le hm (fun N => (evaluator_input_gate_bounds (g N)).1)
  have hL := generated_witness_polynomiallyBounded s a m g hm
  have hregcalls := polynomiallyBounded_add (polynomiallyBounded_const 1) hL
  have hreggates := EncodedOriginalPublicGeneration.gates_polynomiallyBounded s a m g hm
  have hc : PolynomiallyBounded (fun N => (C N).program.constants) := by
    simpa only [C, EncodedSourceIORegeneration.sourceTest_constants] using
      polynomiallyBounded_add hregcalls hcT
  have hg : PolynomiallyBounded (fun N => (C N).program.gates) := by
    simpa only [C, EncodedSourceIORegeneration.sourceTest_gates,
      EncodedOriginalPublicGeneration.publicCircuit_gates] using
      polynomiallyBounded_add hreggates hgT
  have hcalls : PolynomiallyBounded (fun N => (C N).program.calls) := by
    simpa only [C, EncodedSourceIORegeneration.sourceTest_calls] using
      polynomiallyBounded_add hregcalls hcallsT
  obtain ⟨bound,hbound⟩ := implementation_family_envelope
    p hm hr houterST hkey hresponse hsender hgcIO hH hfresh
  have hcostT := EncodedClassicalOriginalBackendFamilies.oracleCost_polynomiallyBounded T
    (fun N op => ((p N).implementation op).measuredResource) hcallsT bound hbound
  have htape := EncodedClassicalOriginalPrimitives.fairBits_polynomialFamily _
    (EncodedOriginalPublicGeneration.tape_polynomiallyBounded s a m g hm)
  have hrecv := EncodedClassicalOriginalPrimitives.receiverFirst_polynomialFamily
    (fun N => (p N).outer) houterRT hkey hfirst
  have hcost : PolynomiallyBounded (fun N =>
      (C N).program.oracleCost (fun op => (impl N op).measuredResource)) := by
    simpa only [C, EncodedSourceIORegeneration.sourceTest_oracleCost, impl,
      sumImplementation, sourceImplementation, Function.comp_def,
      ClassicalOracleBackend.Primitive.measuredResource] using
      polynomiallyBounded_add (polynomiallyBounded_add htape (polynomiallyBounded_mul hL hrecv)) hcostT
  exact EncodedClassicalOriginalBackendFamilies.compiled_polynomialFamily impl C hs
    (polynomiallyBounded_const 1) hc hg hcost

end Family
end NuSeal.EncodedClassicalOriginalPrograms.Programs

#print axioms NuSeal.EncodedClassicalOriginalPrograms.Programs.sourceImplementation_family_envelope
#print axioms NuSeal.EncodedClassicalOriginalPrograms.Programs.compileSourceTest_polynomialFamily
