import Theoretical.Primitives.EncodedClassicalOriginalPrimitives
import Theoretical.Transfer.Encoded.EncodedOriginalQuantumCommon
import Theoretical.Transfer.Encoded.EncodedOriginalQuantumSource

/-! Every algorithm in the classical original construction is actual fair-tape
NAND syntax. The existing semantic reduction is shared through proved exact
law equality with the ordinary classical inclusion in the quantum backend.
This inclusion supplies no quantum security hypothesis. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.EncodedClassicalOriginalPrograms
open EncodedOracleDAG FiniteRealLaw ClassicalOracleBackend
open EncodedOriginalPayload hiding Bits
open EncodedOriginalQuantumPrograms hiding Programs encryptionImplementation hImplementation
open EncodedClassicalOriginalPrimitives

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
  gcIO : ClassicalOracleBackend.Primitive (descriptorWidth g N r k fg) codeWidth
  adversary : ClassicalOracleBackend.Primitive (originalPublicWidth g N keyWidth) dWidth
  fresh : ClassicalOracleBackend.Primitive
    ((originalPublicWidth g N keyWidth+dWidth)+
      payloadWidth g N*cipherWidth g N r codeWidth responseWidth) 1

end

def encryptionImplementation {rO sO keyWidth responseWidth fresh descriptor codeWidth : Nat}
    (outer : EncodedOTPrograms.Programs rO sO keyWidth responseWidth)
    (gcIO : Primitive descriptor codeWidth) :
    Implementation (EncodedKEEncryption.signature fresh descriptor keyWidth codeWidth responseWidth)
  | .fairBits => fairBits fresh
  | .gcIO => gcIO
  | .sender => outer.senderClassical

theorem encryptionImplementation_law_eq {rO sO keyWidth responseWidth fresh descriptor codeWidth : Nat}
    (outer : EncodedOTPrograms.Programs rO sO keyWidth responseWidth)
    (gcIO : Primitive descriptor codeWidth) :
    semantics (encryptionImplementation (fresh := fresh) outer gcIO) =
      QuantumOracleBackend.semantics
        (EncodedOriginalQuantumPrograms.encryptionImplementation
          (fresh := fresh) outer (QuantumOracleBackend.fromClassical gcIO)) := by
  funext op x
  cases op with
  | fairBits => exact (fairBits_law fresh x).trans (QuantumOracleBackend.fairBits_law fresh x).symm
  | gcIO => exact (QuantumOracleBackend.fromClassical_law gcIO x).symm
  | sender => exact (QuantumOracleBackend.fromClassical_law outer.senderClassical x).symm

namespace Programs
variable {s a m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat}
  {g : Compiler.EvaluatorGraph s a m}
  (p : Programs g N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth)

def toCrypto : EncodedOriginalClassicalCrypto.Programs
    g N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth where
  outer := p.outer
  gcIO := p.gcIO
  adversary := QuantumOracleBackend.fromClassical p.adversary
  fresh := QuantumOracleBackend.fromClassical p.fresh

def toQuantum := p.toCrypto.toQuantum

def commonImplementation : Implementation
    (EncodedOriginalExtraction.querySignature (r := r) (k := k) (fg := fg)
      (keyWidth := keyWidth) (codeWidth := codeWidth) (responseWidth := responseWidth)
      (dWidth := dWidth) g N) :=
  sumImplementation (encryptionImplementation (fresh := freshWidth g N r) p.outer p.gcIO)
    (backendImplementation
      (L := payloadWidth g N) (k := Nat.clog 2 (payloadWidth g N))
      (w := cipherWidth g N r codeWidth responseWidth)
      (contextWidth := originalPublicWidth g N keyWidth+dWidth)
      (tapeWidth := repeatedTapeWidth (InnerMatrixScheme.Generated.config g N) (OriginalAlgorithms.repeatCount N))
      p.fresh)

def implementation : Implementation
    (EncodedOriginalControllerResources.signature g N r k fg keyWidth codeWidth responseWidth dWidth) :=
  sumImplementation p.commonImplementation (fun _ => p.adversary)

def rawDecode := p.toQuantum.rawDecode

set_option backward.isDefEq.respectTransparency false in
theorem commonImplementation_law_eq :
    semantics p.commonImplementation = QuantumOracleBackend.semantics p.toQuantum.commonImplementation := by
  rw [commonImplementation, semantics_sumImplementation,
    EncodedOriginalQuantumPrograms.Programs.commonImplementation,
    QuantumOracleBackend.Common.implementation, QuantumOracleBackend.semantics_sumImplementation,
    encryptionImplementation_law_eq, backendImplementation_law_eq]
  rfl

theorem implementation_law_eq :
    semantics p.implementation = QuantumOracleBackend.semantics p.toQuantum.implementation := by
  funext op x
  cases op with
  | inl op => exact congrFun (congrFun p.commonImplementation_law_eq op) x
  | inr op => exact (QuantumOracleBackend.fromClassical_law p.adversary x).symm

def sourceImplementation : Implementation
    (EncodedSourceIORegeneration.signature (EncodedOriginalPublicGeneration.tapeWidth g N) keyWidth)
  | .fairTape => fairBits (EncodedOriginalPublicGeneration.tapeWidth g N)
  | .receiverFirst => receiverFirst p.outer

theorem sourceImplementation_law_eq (hcorrect : p.outer.Correct) :
    semantics p.sourceImplementation = QuantumOracleBackend.semantics p.toQuantum.sourceImplementation := by
  funext op x
  cases op with
  | fairTape => exact (fairBits_law _ x).trans (QuantumOracleBackend.fairBits_law _ x).symm
  | receiverFirst =>
      exact (receiverFirst_law p.outer hcorrect x).trans
        (p.outer.receiverFirstQuantum_law hcorrect x).symm

def compileTest {ImageST ImageResponse : Type*} (imageOT : CircuitOT r k fg ImageST ImageResponse)
    (a0 : ℚ) (kappa : Nat) (ha : 0<a0) (hk : 0<kappa) : Primitive (originalPublicWidth g N keyWidth) 1 :=
  compiledPrimitive p.implementation
    (EncodedOriginalPublicT.circuit (keyWidth := keyWidth) (codeWidth := codeWidth)
      (responseWidth := responseWidth) (dWidth := dWidth) g N imageOT a0 kappa ha hk)

set_option backward.isDefEq.respectTransparency false in
theorem compileTest_law_eq {ImageST ImageResponse : Type*}
    (imageOT : CircuitOT r k fg ImageST ImageResponse)
    (a0 : ℚ) (kappa : Nat) (ha : 0<a0) (hk : 0<kappa) (x : Bits (originalPublicWidth g N keyWidth)) :
    (p.compileTest imageOT a0 kappa ha hk).law x =
      (p.toQuantum.compileTest imageOT a0 kappa ha hk).law x := by
  rw [compileTest, compiledPrimitive_law, implementation_law_eq,
    EncodedOriginalQuantumPrograms.Programs.compileTest, QuantumOracleBackend.flatCompile_law]

def compileSourceTest {ImageST ImageResponse : Type*}
    (imageOT : CircuitOT r k fg ImageST ImageResponse)
    (a0 : ℚ) (kappa : Nat) (ha : 0<a0) (hk : 0<kappa) : Primitive s 1 :=
  compiledPrimitive (sumImplementation p.sourceImplementation p.implementation)
    (EncodedOriginalSourceIOTest.circuit (keyWidth := keyWidth) (codeWidth := codeWidth)
      (responseWidth := responseWidth) (dWidth := dWidth) g N imageOT a0 kappa ha hk)

set_option backward.isDefEq.respectTransparency false in
theorem compileSourceTest_law_eq {ImageST ImageResponse : Type*}
    (imageOT : CircuitOT r k fg ImageST ImageResponse) (hcorrect : p.outer.Correct)
    (a0 : ℚ) (kappa : Nat) (ha : 0<a0) (hk : 0<kappa) (x : Bits s) :
    (p.compileSourceTest imageOT a0 kappa ha hk).law x =
      (p.toQuantum.compileSourceTest imageOT a0 kappa ha hk).law x := by
  rw [compileSourceTest, compiledPrimitive_law, semantics_sumImplementation,
    sourceImplementation_law_eq _ hcorrect, implementation_law_eq,
    EncodedOriginalQuantumPrograms.Programs.compileSourceTest, QuantumOracleBackend.flatCompile_law,
    QuantumOracleBackend.semantics_sumImplementation]

end Programs
end NuSeal.EncodedClassicalOriginalPrograms

#print axioms NuSeal.EncodedClassicalOriginalPrograms.Programs
#print axioms NuSeal.EncodedClassicalOriginalPrograms.encryptionImplementation
#print axioms NuSeal.EncodedClassicalOriginalPrograms.encryptionImplementation_law_eq
#print axioms NuSeal.EncodedClassicalOriginalPrograms.Programs.toCrypto
#print axioms NuSeal.EncodedClassicalOriginalPrograms.Programs.toQuantum
#print axioms NuSeal.EncodedClassicalOriginalPrograms.Programs.commonImplementation
#print axioms NuSeal.EncodedClassicalOriginalPrograms.Programs.implementation
#print axioms NuSeal.EncodedClassicalOriginalPrograms.Programs.rawDecode
#print axioms NuSeal.EncodedClassicalOriginalPrograms.Programs.commonImplementation_law_eq
#print axioms NuSeal.EncodedClassicalOriginalPrograms.Programs.implementation_law_eq
#print axioms NuSeal.EncodedClassicalOriginalPrograms.Programs.sourceImplementation
#print axioms NuSeal.EncodedClassicalOriginalPrograms.Programs.sourceImplementation_law_eq
#print axioms NuSeal.EncodedClassicalOriginalPrograms.Programs.compileTest
#print axioms NuSeal.EncodedClassicalOriginalPrograms.Programs.compileTest_law_eq
#print axioms NuSeal.EncodedClassicalOriginalPrograms.Programs.compileSourceTest
#print axioms NuSeal.EncodedClassicalOriginalPrograms.Programs.compileSourceTest_law_eq
