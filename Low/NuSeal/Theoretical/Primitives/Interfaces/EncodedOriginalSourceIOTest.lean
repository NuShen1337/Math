import Theoretical.Encryption.Encoded.EncodedOriginalPublicT
import Theoretical.Source.EncodedSourceIORegenerationTest

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! The full code-input source-iO distinguisher is the original rebuild/test
kernel, now connected to the actual Comp/M/OT/H/query/count/verify controller. -/
noncomputable section
namespace NuSeal.EncodedOriginalSourceIOTest
open EncodedOracleDAG EncodedKEEncryption FiniteRealLaw InnerMatrixScheme
open EncodedOriginalPayload hiding Bits

variable {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N : Nat)
  {r k fg keyWidth codeWidth responseWidth dWidth : Nat}
  {ImageST ImageResponse : Type*}
local notation "PSize" => OriginalAlgorithms.repeatCount N * Config.payloadLength (Generated.config g N)
local notation "Lw" => ConcreteKEExtraction.L g N
local notation "KnownSize" => KE.knownCount (ConcreteKEExtraction.K g N PSize) Lw
local notation "CipherSize" => ciphertextLength Lw KnownSize r codeWidth responseWidth

variable [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
  {OuterRT OuterST : Type*} [Fintype OuterST] [Nonempty OuterST]
  (outer : TwoMessageOT OuterRT OuterST (Bits keyWidth) (Bits responseWidth))
  (imageOT : CircuitOT r k fg ImageST ImageResponse)
  (gcIO : Bits (gcWidth (ConcreteKEExtraction.L g N)
    (KE.knownCount (ConcreteKEExtraction.K g N
      (OriginalAlgorithms.repeatCount N * Config.payloadLength (Generated.config g N)))
      (ConcreteKEExtraction.L g N)) r k fg
    (ConcreteKEExtraction.cap g N
      (OriginalAlgorithms.repeatCount N * Config.payloadLength (Generated.config g N)))) →
    FiniteRealLaw (Bits codeWidth))
  (Hraw : Bits (originalPublicWidth g N keyWidth) → FiniteRealLaw (Bits dWidth))
  (rawDecode : Bits (originalPublicWidth g N keyWidth+dWidth) →
    (Fin (OriginalAlgorithms.repeatCount N * Config.payloadLength (Generated.config g N)) →
      Bits (ciphertextLength (ConcreteKEExtraction.L g N)
        (KE.knownCount (ConcreteKEExtraction.K g N
          (OriginalAlgorithms.repeatCount N * Config.payloadLength (Generated.config g N)))
          (ConcreteKEExtraction.L g N)) r codeWidth responseWidth)) → FiniteRealLaw Bool)

variable [Fintype OuterRT] [Nonempty OuterRT]

def circuit (a0 : ℚ) (kappa : Nat) (ha : 0<a0) (hk : 0<kappa) :=
  EncodedSourceIORegeneration.sourceTest g N keyWidth
    (EncodedOriginalPublicT.circuit (keyWidth := keyWidth) (codeWidth := codeWidth)
      (responseWidth := responseWidth) (dWidth := dWidth) g N imageOT a0 kappa ha hk)

def semantics := sumSemantics
  (EncodedSourceIORegeneration.primitiveSemantics (tape := EncodedOriginalPublicGeneration.tapeWidth g N) outer)
  (EncodedOriginalExtraction.Raw.semantics g N outer gcIO Hraw rawDecode)

def testOnBits (a0 : ℚ) (kappa : Nat) (ha : 0<a0) (hk : 0<kappa) (code : Bits s) :
    FiniteRealLaw Bool :=
  ((circuit (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
    (dWidth := dWidth) g N imageOT a0 kappa ha hk).eval
      (semantics g N outer gcIO Hraw rawDecode) code).map (fun y => y 0)

/-- The original source-iO endpoint includes every regenerated public field,
one H call, all fresh probes and executable T. No cached public sample is used. -/
theorem testOnBits_eq (a0 : ℚ) (kappa : Nat) (ha : 0<a0) (hk : 0<kappa) (code : Bits s) :
    testOnBits g N outer imageOT gcIO Hraw rawDecode a0 kappa ha hk code =
    sourceIOTest
      (PublicSourceReduction.rebuild
        (ConcretePublicModel.publicData g N (Generated.metadata g N)) outer.first
        (EncodedOriginalPublicT.typedH g N Hraw)
        (EncodedOriginalPublicT.experiment g N outer imageOT gcIO rawDecode)
        (EncodedOriginalPublicT.probes g N outer imageOT gcIO) a0 kappa)
      (PublicSourceReduction.test (ConcretePublicModel.verify g N)) code := by
  have h := EncodedSourceIORegeneration.sourceTest_refines g N keyWidth outer
    (EncodedOriginalExtraction.Raw.semantics g N outer gcIO Hraw rawDecode)
    (EncodedOriginalPublicT.circuit (keyWidth := keyWidth) (codeWidth := codeWidth)
      (responseWidth := responseWidth) (dWidth := dWidth) g N imageOT a0 kappa ha hk)
    (PublicExtraction.test (EncodedOriginalPublicT.typedH g N Hraw)
      (EncodedOriginalPublicT.experiment g N outer imageOT gcIO rawDecode)
      (EncodedOriginalPublicT.probes g N outer imageOT gcIO)
      (ConcretePublicModel.verify g N) a0 kappa)
    (fun p => EncodedOriginalPublicT.testOnBits_eq g N outer imageOT gcIO Hraw rawDecode a0 kappa ha hk p)
    code
  refine h.trans ?_
  apply eq_of_expect_eq
  intro f
  simp only [sourceIOTest,PublicSourceReduction.rebuild,PublicSourceReduction.test,
    PublicSourceReduction.outKey,PublicExtraction.test,expect_bind,expect_map]
  rfl

end NuSeal.EncodedOriginalSourceIOTest
