import Theoretical.Primitives.EncodedOTPrograms
import Theoretical.Transfer.Encoded.EncodedOriginalControllerResources
import Theoretical.Transfer.Quantum.QuantumOracleBackendCommon

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! The original controller's primitive calls are actual supplied algorithm
data. Honest OT laws are definitions from its NAND code; gcIO, H and the
combined fresh decoder have derived Born laws. No arbitrary target kernel is
asserted realizable, and no whole-wrapper efficiency certificate is accepted. -/
noncomputable section
namespace NuSeal.EncodedOriginalQuantumPrograms
open EncodedOracleDAG FiniteRealLaw
open EncodedOriginalPayload hiding Bits

abbrev payloadWidth {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N : Nat) :=
  EncodedCommonOracle.Original.Resources.payloadLength g N
abbrev knownWidth {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N : Nat) :=
  EncodedCommonOracle.Original.Resources.knownLength g N
abbrev cipherWidth {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N r codeWidth responseWidth : Nat) :=
  EncodedKEEncryption.ciphertextLength (ConcreteKEExtraction.L g N) (knownWidth g N) r codeWidth responseWidth
abbrev descriptorWidth {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N r k fg : Nat) :=
  EncodedKEEncryption.gcWidth (ConcreteKEExtraction.L g N) (knownWidth g N) r k fg
    (ConcreteKEExtraction.cap g N (payloadWidth g N))
abbrev freshWidth {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N r : Nat) :=
  EncodedKEEncryption.freshLength (ConcreteKEExtraction.L g N+knownWidth g N) r

-- Keep generated no-confusion comparisons from expanding public numeric widths.
-- Normal reducibility is restored before the executable constructors below.
section
attribute [local irreducible] EncodedCommonOracle.Original.Resources.payloadLength
  EncodedCommonOracle.Original.Resources.knownLength originalPublicWidth
  ConcreteKEExtraction.L ConcreteKEExtraction.cap
  GarblingCircuit.descriptionLength EncodedKEEncryption.ciphertextLength

structure Programs {s a m : Nat} (g : Compiler.EvaluatorGraph s a m)
    (N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat) where
  outer : EncodedOTPrograms.Programs outerRT outerST keyWidth responseWidth
  gcIO : QuantumOracleBackend.Primitive (descriptorWidth g N r k fg) codeWidth
  adversary : QuantumOracleBackend.Primitive (originalPublicWidth g N keyWidth) dWidth
  fresh : QuantumOracleBackend.Primitive
    ((originalPublicWidth g N keyWidth+dWidth)+payloadWidth g N*cipherWidth g N r codeWidth responseWidth) 1

end

def encryptionImplementation {rO sO keyWidth responseWidth fresh descriptor codeWidth : Nat}
    (outer : EncodedOTPrograms.Programs rO sO keyWidth responseWidth)
    (gcIO : QuantumOracleBackend.Primitive descriptor codeWidth) :
    QuantumOracleBackend.Implementation
      (EncodedKEEncryption.signature fresh descriptor keyWidth codeWidth responseWidth)
  | .fairBits => QuantumOracleBackend.fairBits fresh
  | .gcIO => gcIO
  | .sender => outer.senderQuantum

theorem encryptionImplementation_semantics {rO sO keyWidth responseWidth fresh descriptor codeWidth : Nat}
    (outer : EncodedOTPrograms.Programs rO sO keyWidth responseWidth)
    (hcorrect : outer.Correct) (gcIO : QuantumOracleBackend.Primitive descriptor codeWidth) :
    QuantumOracleBackend.semantics (encryptionImplementation (fresh := fresh) outer gcIO) =
      EncodedKEEncryption.primitiveSemantics (freshWidth := fresh) (outer.toOT hcorrect) gcIO.law := by
  funext op args
  cases op with
  | fairBits => exact QuantumOracleBackend.fairBits_law fresh args
  | gcIO => rfl
  | sender => exact outer.senderQuantum_primitiveSemantics hcorrect gcIO.law args

def hImplementation {p d : Nat} (H : QuantumOracleBackend.Primitive p d) :
    QuantumOracleBackend.Implementation (EncodedExtractionController.hSignature p d) := fun _ => H

theorem hImplementation_semantics {p d : Nat} (H : QuantumOracleBackend.Primitive p d) :
    QuantumOracleBackend.semantics (hImplementation H) = (fun _ => H.law) := rfl

namespace Programs
variable {s a m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat}
  {g : Compiler.EvaluatorGraph s a m}
  (p : Programs g N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth)

def implementation : QuantumOracleBackend.Implementation
    (EncodedOriginalControllerResources.signature g N r k fg keyWidth codeWidth responseWidth dWidth) :=
  QuantumOracleBackend.sumImplementation
    (QuantumOracleBackend.Common.implementation
      (L := payloadWidth g N) (k := Nat.clog 2 (payloadWidth g N))
      (w := cipherWidth g N r codeWidth responseWidth)
      (contextWidth := originalPublicWidth g N keyWidth+dWidth)
      (tapeWidth := repeatedTapeWidth (InnerMatrixScheme.Generated.config g N) (OriginalAlgorithms.repeatCount N))
      (encryptionImplementation (fresh := freshWidth g N r) p.outer p.gcIO) p.fresh)
    (hImplementation p.adversary)

def rawDecode := EncodedCommonOracle.decodeFromFlat (QuantumOracleBackend.Common.rawKernel p.fresh)

/-- Pointwise equality on every primitive input word; neither H nor fresh
decoding receives a host-normalized public input. -/
theorem implementation_semantics (hcorrect : p.outer.Correct) :
    QuantumOracleBackend.semantics p.implementation =
      EncodedOriginalExtraction.Raw.semantics g N (p.outer.toOT hcorrect) p.gcIO.law
        p.adversary.law p.rawDecode := by
  rw [implementation,QuantumOracleBackend.semantics_sumImplementation,
    QuantumOracleBackend.Common.implementation_semantics,encryptionImplementation_semantics _ hcorrect,
    hImplementation_semantics]
  rfl

def compileTest {ImageST ImageResponse : Type*} (imageOT : CircuitOT r k fg ImageST ImageResponse)
    (a0 : ℚ) (kappa : Nat) (ha : 0<a0) (hk : 0<kappa) :
    QuantumOracleBackend.Primitive (originalPublicWidth g N keyWidth) 1 :=
  QuantumOracleBackend.flatCompile p.implementation
    (EncodedOriginalPublicT.circuit (keyWidth := keyWidth) (codeWidth := codeWidth)
      (responseWidth := responseWidth) (dWidth := dWidth) g N imageOT a0 kappa ha hk)

/-- The original public T is now the Born law of one actual finite gate list.
Only original honest OT correctness is used to form the existing OT interface. -/
theorem compileTest_law {ImageST ImageResponse : Type*}
    [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
    (imageOT : CircuitOT r k fg ImageST ImageResponse) (hcorrect : p.outer.Correct)
    (a0 : ℚ) (kappa : Nat) (ha : 0<a0) (hk : 0<kappa)
    (pub : OriginalPublic g N keyWidth) :
    ((p.compileTest imageOT a0 kappa ha hk).law (encodeOriginalPublic g N keyWidth pub)).map (fun y => y 0) =
      PublicExtraction.test (EncodedOriginalPublicT.typedH g N p.adversary.law)
        (EncodedOriginalPublicT.experiment g N (p.outer.toOT hcorrect) imageOT p.gcIO.law p.rawDecode)
        (EncodedOriginalPublicT.probes g N (p.outer.toOT hcorrect) imageOT p.gcIO.law)
        (ConcretePublicModel.verify g N) a0 kappa pub := by
  rw [compileTest,QuantumOracleBackend.flatCompile_law,implementation_semantics _ hcorrect]
  exact EncodedOriginalPublicT.testOnBits_eq g N (p.outer.toOT hcorrect) imageOT p.gcIO.law
    p.adversary.law p.rawDecode a0 kappa ha hk pub

end Programs
end NuSeal.EncodedOriginalQuantumPrograms
