import Theoretical.Transfer.Encoded.EncodedOriginalQuantumPrograms
import Theoretical.Primitives.EncodedOTProgramsResources

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-!
The original public T has polynomial measured resources from the actual
algorithm data. The accepted gcIO, adversary and fresh-decoder bounds concern
their finite programs, including their stored code/advice. Honest OT costs are
derived from its actual NAND gate counts and tape widths. Every fair sampler
width is derived from the original generated dimensions. No complete primitive
implementation or extraction-controller efficiency premise is introduced.
-/
noncomputable section
namespace NuSeal.EncodedOriginalQuantumPrograms
open EncodedOracleDAG WrapperResources NandMachineFamilyResources
open EncodedOriginalPayload hiding Bits
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

namespace Programs

/-- The sum covers precisely the eight actual primitive programs used by T.
Measured resources include wire storage, instruction literals and advice. -/
def primitiveBudget {s a m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat}
    {g : Compiler.EvaluatorGraph s a m}
    (p : Programs g N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth) : Nat :=
  (QuantumOracleBackend.fairBits (freshWidth g N r)).measuredResource+
  p.gcIO.measuredResource+p.outer.senderQuantum.measuredResource+
  p.fresh.measuredResource+(QuantumOracleBackend.fairBits 1).measuredResource+
  (QuantumOracleBackend.fairBits
    (repeatedTapeWidth (InnerMatrixScheme.Generated.config g N) (OriginalAlgorithms.repeatCount N))).measuredResource+
  (QuantumOracleBackend.fairBits (Nat.clog 2 (payloadWidth g N))).measuredResource+
  p.adversary.measuredResource

theorem implementation_le_primitiveBudget
    {s a m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat}
    {g : Compiler.EvaluatorGraph s a m}
    (p : Programs g N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth)
    (op : (EncodedOriginalControllerResources.signature g N r k fg keyWidth codeWidth responseWidth dWidth).Op) :
    (p.implementation op).measuredResource ≤ p.primitiveBudget := by
  rcases op with (op | op)
  · rcases op with (op | op)
    · cases op <;>
        simp only [implementation, QuantumOracleBackend.sumImplementation,
          QuantumOracleBackend.Common.implementation, encryptionImplementation, primitiveBudget] <;> omega
    · cases op <;>
        simp only [implementation, QuantumOracleBackend.sumImplementation,
          QuantumOracleBackend.Common.implementation, QuantumOracleBackend.Common.backendImplementation,
          primitiveBudget] <;> omega
  · simp only [implementation, QuantumOracleBackend.sumImplementation,
      hImplementation, primitiveBudget]
    omega

section Family
variable {s a m r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat → Nat}
  {g : ∀ N, Compiler.EvaluatorGraph (s N) (a N) (m N)}
  (p : ∀ N, Programs (g N) N (r N) (k N) (fg N) (outerRT N) (outerST N)
    (keyWidth N) (codeWidth N) (responseWidth N) (dWidth N))

variable (hm : PolynomiallyBounded m) (hr : PolynomiallyBounded r)
  (houterST : PolynomiallyBounded outerST) (hkey : PolynomiallyBounded keyWidth)
  (hresponse : PolynomiallyBounded responseWidth)
  (hsender : PolynomiallyBounded (fun N => (p N).outer.senderCircuit.gates))
  (hgcIO : QuantumOracleBackend.PolynomialFamily (fun N => (p N).gcIO))
  (hH : QuantumOracleBackend.PolynomialFamily (fun N => (p N).adversary))
  (hfresh : QuantumOracleBackend.PolynomialFamily (fun N => (p N).fresh))

include hm hr houterST hkey hresponse hsender hgcIO hH hfresh in
/-- A bound on actual supplied primitive/adversary program families is an
algorithmic resource premise, not a new cryptographic security assumption. -/
theorem primitiveBudget_polynomiallyBounded :
    PolynomiallyBounded (fun N => (p N).primitiveBudget) := by
  have hL := generated_witness_polynomiallyBounded s a m g hm
  have hknown := EncodedCommonOracle.Original.Resources.known_polynomiallyBounded s a m g hm
  have hwidth : PolynomiallyBounded (fun N => freshWidth (g N) N (r N)) := by
    unfold freshWidth EncodedKEEncryption.freshLength
    exact polynomiallyBounded_add (polynomiallyBounded_add hL hknown)
      (polynomiallyBounded_mul (polynomiallyBounded_add hL hknown)
        (polynomiallyBounded_mul (polynomiallyBounded_const 2) hr))
  have hfair := QuantumOracleBackend.fairBits_polynomialFamily _ hwidth
  have hsend := EncodedOTPrograms.Programs.senderQuantum_polynomialFamily
    (fun N => (p N).outer) houterST hkey hresponse hsender
  have hbit := QuantumOracleBackend.fairBits_polynomialFamily (fun _ => 1)
    (polynomiallyBounded_const 1)
  have htape := QuantumOracleBackend.fairBits_polynomialFamily _
    (EncodedCommonOracle.Original.Resources.tape_polynomiallyBounded s a m g hm)
  have hmenu := QuantumOracleBackend.fairBits_polynomialFamily _
    (polynomiallyBounded_of_le
      (EncodedCommonOracle.Original.Resources.payload_polynomiallyBounded s a m g hm)
      (fun N => WrapperResources.clog_two_le_self (payloadWidth (g N) N)))
  exact polynomiallyBounded_add (polynomiallyBounded_add
    (polynomiallyBounded_add (polynomiallyBounded_add (polynomiallyBounded_add
      (polynomiallyBounded_add (polynomiallyBounded_add hfair hgcIO) hsend) hfresh) hbit) htape)
      hmenu) hH

include hm hr houterST hkey hresponse hsender hgcIO hH hfresh in
/-- Choose one monomial before the security parameter and operation. -/
theorem implementation_family_envelope :
    ∃ bound : Monomial, ∀ N op, ((p N).implementation op).measuredResource ≤ bound.eval N := by
  obtain ⟨bound,hbound⟩ := primitiveBudget_polynomiallyBounded
    p hm hr houterST hkey hresponse hsender hgcIO hH hfresh
  exact ⟨bound,fun N op => ((p N).implementation_le_primitiveBudget op).trans (hbound N)⟩

variable (hk : PolynomiallyBounded k) (hfg : PolynomiallyBounded fg)
  (hcode : PolynomiallyBounded codeWidth) (hd : PolynomiallyBounded dWidth)
  {ImageST ImageResponse : Nat → Type*}
  (imageOT : ∀ N, CircuitOT (r N) (k N) (fg N) (ImageST N) (ImageResponse N))
  (Ca da : Nat) (hCa : 0<Ca)

include hm hr houterST hkey hresponse hsender hgcIO hH hfresh hk hfg hcode hd in
/-- The original T, at its exact inverse-polynomial threshold and kappa=N+2,
is a polynomial family of actual flat finite gate programs. -/
theorem compileTest_polynomialFamily :
    QuantumOracleBackend.PolynomialFamily (fun N => (p N).compileTest (imageOT N)
      (inverseThreshold Ca da N) (N+2) (inverseThreshold_pos Ca da N hCa) (by omega)) := by
  obtain ⟨bound,hbound⟩ := implementation_family_envelope
    p hm hr houterST hkey hresponse hsender hgcIO hH hfresh
  exact EncodedOriginalControllerResources.flat_polynomialFamily
    s a m r k fg keyWidth codeWidth responseWidth dWidth g imageOT Ca da hCa
    hm hr hk hfg hkey hcode hresponse hd (fun N => (p N).implementation) bound hbound

end Family
end Programs
end NuSeal.EncodedOriginalQuantumPrograms

#print axioms NuSeal.EncodedOriginalQuantumPrograms.Programs.primitiveBudget
#print axioms NuSeal.EncodedOriginalQuantumPrograms.Programs.implementation_le_primitiveBudget
#print axioms NuSeal.EncodedOriginalQuantumPrograms.Programs.primitiveBudget_polynomiallyBounded
#print axioms NuSeal.EncodedOriginalQuantumPrograms.Programs.implementation_family_envelope
#print axioms NuSeal.EncodedOriginalQuantumPrograms.Programs.compileTest_polynomialFamily
