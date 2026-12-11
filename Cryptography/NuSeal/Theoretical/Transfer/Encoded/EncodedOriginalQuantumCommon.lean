import Theoretical.Transfer.Encoded.EncodedOriginalQuantumPrograms
import Theoretical.Primitives.EncodedKEHybridOriginalResourcesFlat

set_option backward.isDefEq.respectTransparency false

/-! Actual primitive algorithm data for the original common-oracle test used
by all KE hybrid wrappers. H is not called here: its fixed classical d is
charged literal advice in the original common-test factory. -/
noncomputable section
namespace NuSeal.EncodedOriginalQuantumPrograms.Programs
open EncodedOracleDAG FiniteRealLaw
open EncodedOriginalPayload hiding Bits

variable {s a m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat}
  {g : Compiler.EvaluatorGraph s a m}
  (p : Programs g N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth)

def commonImplementation : QuantumOracleBackend.Implementation
    (EncodedOriginalExtraction.querySignature (r := r) (k := k) (fg := fg)
      (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
      (dWidth := dWidth) g N) :=
  QuantumOracleBackend.Common.implementation
    (L := payloadWidth g N) (k := Nat.clog 2 (payloadWidth g N))
    (w := cipherWidth g N r codeWidth responseWidth)
    (contextWidth := originalPublicWidth g N keyWidth+dWidth)
    (tapeWidth := repeatedTapeWidth (InnerMatrixScheme.Generated.config g N) (OriginalAlgorithms.repeatCount N))
    (encryptionImplementation (fresh := freshWidth g N r) p.outer p.gcIO) p.fresh

theorem commonImplementation_eq (op) :
    p.commonImplementation op = p.implementation (Sum.inl op) := rfl

theorem commonImplementation_semantics (hcorrect : p.outer.Correct) :
    QuantumOracleBackend.semantics p.commonImplementation =
      EncodedCommonOracle.Original.rawRuntimeSemantics (r := r) (k := k) (fg := fg)
        (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
        g N (p.outer.toOT hcorrect) p.gcIO.law p.rawDecode (Nat.clog 2 (payloadWidth g N)) := by
  rw [commonImplementation,QuantumOracleBackend.Common.implementation_semantics,
    encryptionImplementation_semantics _ hcorrect]
  rfl

def compileCommon {ImageST ImageResponse : Type*}
    (imageOT : CircuitOT r k fg ImageST ImageResponse)
    (pub : OriginalPublic g N keyWidth) (d : Bits dWidth) :
    QuantumOracleBackend.Primitive (cipherWidth g N r codeWidth responseWidth) 1 :=
  QuantumOracleBackend.flatCompile p.commonImplementation
    (EncodedKEHybrid.Original.circuit (codeWidth := codeWidth) (responseWidth := responseWidth)
      g N imageOT pub d)

/-- The complete original common test has a physical flat-program witness. -/
theorem compileCommon_law {ImageST ImageResponse : Type*}
    [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
    (imageOT : CircuitOT r k fg ImageST ImageResponse) (hcorrect : p.outer.Correct)
    (pub : OriginalPublic g N keyWidth) (d : Bits dWidth)
    (challenge : ConcreteKEExtraction.Cipher g N (payloadWidth g N) r (Bits codeWidth) (Bits responseWidth)) :
    ((p.compileCommon imageOT pub d).law (EncodedKEEncryption.encodeCiphertext challenge)).map (fun y => y 0) =
      (EncodedOriginalPublicT.experiment g N (p.outer.toOT hcorrect) imageOT p.gcIO.law p.rawDecode
        (pub,d)).commonOracle (nextPowerOfTwo (payloadWidth g N)) challenge := by
  rw [compileCommon,QuantumOracleBackend.flatCompile_law,commonImplementation_semantics _ hcorrect]
  exact EncodedKEHybrid.Original.circuit_encoded_law g N (p.outer.toOT hcorrect) imageOT p.gcIO.law
    p.rawDecode pub d challenge

end NuSeal.EncodedOriginalQuantumPrograms.Programs
