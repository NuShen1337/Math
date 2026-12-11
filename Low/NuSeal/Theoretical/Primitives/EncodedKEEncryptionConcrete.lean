import Theoretical.Primitives.EncodedKEEncryptionFamily
import Theoretical.Primitives.EncodedKEEncryptionCodec
import Theoretical.Primitives.GCProgramSerializationGenerated
-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

namespace NuSeal.EncodedKEEncryption.Concrete
open NandArithmetic GarblingCircuit FiniteRealLaw WrapperResources NandMachineFamilyResources
variable {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N payloadLength : Nat)
  {r k fg keyWidth codeWidth responseWidth : Nat} {ImageST ImageResponse : Type*}
  (imageOT : CircuitOT r k fg ImageST ImageResponse)
noncomputable def endpointCircuit :=
  encryptionCircuit (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
    imageOT.firstCircuit (ConcreteKEExtraction.circuit g N payloadLength)
theorem endpointCircuit_exact {RT ST : Type*} [Fintype ST] [Nonempty ST]
    (outer : TwoMessageOT RT ST (Bits keyWidth) (Bits responseWidth))
    (gcIO : Bits (descriptionLength (ConcreteKEExtraction.arity g N payloadLength) r k 2 fg
      (ConcreteKEExtraction.cap g N payloadLength)) → FiniteRealLaw (Bits codeWidth))
    (keys : Fin (ConcreteKEExtraction.L g N) → Bits keyWidth)
    (knownInput : Bits (KE.knownCount (ConcreteKEExtraction.K g N payloadLength) (ConcreteKEExtraction.L g N))) :
    (endpointCircuit (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
      g N payloadLength imageOT).eval (primitiveSemantics outer gcIO) (guardedInput true keys knownInput) =
      (KE.encryptionLaw outer imageOT.toOT.first (fun p => gcIO (description (optionCode imageOT.firstCircuit p)))
        (ConcreteKEExtraction.circuit g N payloadLength) keys knownInput).map encodeCiphertext :=
  encryptionCircuit_exact outer gcIO imageOT.firstCircuit (ConcreteKEExtraction.circuit g N payloadLength) keys knownInput
theorem endpointCircuit_decoded_exact {RT ST : Type*} [Fintype ST] [Nonempty ST]
    (outer : TwoMessageOT RT ST (Bits keyWidth) (Bits responseWidth))
    (gcIO : Bits (descriptionLength (ConcreteKEExtraction.arity g N payloadLength) r k 2 fg
      (ConcreteKEExtraction.cap g N payloadLength)) → FiniteRealLaw (Bits codeWidth))
    (keys : Fin (ConcreteKEExtraction.L g N) → Bits keyWidth)
    (knownInput : Bits (KE.knownCount (ConcreteKEExtraction.K g N payloadLength) (ConcreteKEExtraction.L g N))) :
    ((endpointCircuit (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
      g N payloadLength imageOT).eval (primitiveSemantics outer gcIO) (guardedInput true keys knownInput)).map decodeCiphertext =
      KE.encryptionLaw outer imageOT.toOT.first (fun p => gcIO (description (optionCode imageOT.firstCircuit p)))
        (ConcreteKEExtraction.circuit g N payloadLength) keys knownInput := by
  rw [endpointCircuit_exact]
  apply eq_of_expect_eq
  intro test
  simp only [expect_map, decode_encode_ciphertext]
section Family
variable (s a m payload r k fg keyWidth codeWidth responseWidth : Nat → Nat)
  (g : ∀ N, Compiler.EvaluatorGraph (s N) (a N) (m N))
  (hgraph : PolynomiallyBounded m) (hpayload : PolynomiallyBounded payload)
  (hr : PolynomiallyBounded r) (hk : PolynomiallyBounded k) (hfg : PolynomiallyBounded fg)
  (hkey : PolynomiallyBounded keyWidth) (hcode : PolynomiallyBounded codeWidth)
  (hresponse : PolynomiallyBounded responseWidth) {ImageST ImageResponse : Nat → Type*}
  (imageOT : ∀ N, CircuitOT (r N) (k N) (fg N) (ImageST N) (ImageResponse N))
include hgraph hpayload hr hk hfg hkey hcode hresponse in
/-- Lw, known-input width and C_KE capacity are derived from the actual generated
public graph. All externally assumed sizes are genuine primitive bit widths. -/
theorem generated_encryption_wire_envelope :
    ∃ bound : Monomial, ∀ N, (endpointCircuit (keyWidth := keyWidth N) (codeWidth := codeWidth N)
      (responseWidth := responseWidth N) (g N) N (payload N) (imageOT N)).wires ≤ bound.eval N := by
  have hL := generated_witness_polynomiallyBounded s a m g hgraph
  have hK := generated_kappa_polynomiallyBounded s a m payload g hgraph hpayload
  have hc := GCProgramSerialization.Concrete.generated_capacity_polynomiallyBounded s a m payload g hgraph hpayload
  have hknown : PolynomiallyBounded (fun N => KE.knownCount
      (ConcreteKEExtraction.K (g N) N (payload N)) (ConcreteKEExtraction.L (g N) N)) :=
    polynomiallyBounded_add hK (polynomiallyBounded_add hL (polynomiallyBounded_const 1))
  exact encryptionFamily_wire_envelope (fun N => ConcreteKEExtraction.L (g N) N)
    (fun N => KE.knownCount (ConcreteKEExtraction.K (g N) N (payload N)) (ConcreteKEExtraction.L (g N) N))
    r k fg (fun N => ConcreteKEExtraction.cap (g N) N (payload N)) keyWidth codeWidth responseWidth
    hL hknown hr hk hfg hc hkey hcode hresponse (fun N => (imageOT N).firstCircuit)
    (fun N => ConcreteKEExtraction.circuit (g N) N (payload N))
end Family
end NuSeal.EncodedKEEncryption.Concrete
