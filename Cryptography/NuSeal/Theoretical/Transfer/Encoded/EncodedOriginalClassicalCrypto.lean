import Theoretical.Transfer.Encoded.EncodedOriginalQuantumCommon
import Theoretical.Transfer.Encoded.EncodedOriginalQuantumSource

/-! The original honest obfuscator remains classical. The finite-gate backend
only embeds its existing fair-tape/NAND law; H and the fresh decoder may use the
accepted quantum circuit model. No quantum honest obfuscator is substituted. -/
noncomputable section
namespace NuSeal.EncodedOriginalClassicalCrypto
open EncodedOracleDAG FiniteRealLaw EncodedOriginalQuantumPrograms
open EncodedOriginalPayload hiding Bits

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
  adversary : QuantumOracleBackend.Primitive (originalPublicWidth g N keyWidth) dWidth
  fresh : QuantumOracleBackend.Primitive
    ((originalPublicWidth g N keyWidth+dWidth)+payloadWidth g N*cipherWidth g N r codeWidth responseWidth) 1

end

namespace Programs
variable {s a m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat}
  {g : Compiler.EvaluatorGraph s a m}
  (p : Programs g N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth)

def toQuantum : EncodedOriginalQuantumPrograms.Programs
    g N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth where
  outer := p.outer
  gcIO := QuantumOracleBackend.fromClassical p.gcIO
  adversary := p.adversary
  fresh := p.fresh

@[simp] theorem gcIO_law (bits : Bits (descriptorWidth g N r k fg)) :
    p.toQuantum.gcIO.law bits = p.gcIO.law bits :=
  QuantumOracleBackend.fromClassical_law p.gcIO bits

theorem gcIO_kernel : p.toQuantum.gcIO.law = p.gcIO.law :=
  funext (p.gcIO_law)

/-- The reduction's actual gate program uses exactly the original classical
obfuscation distribution, including its complete fair random tape. -/
theorem compileTest_law {ImageST ImageResponse : Type*}
    [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
    (imageOT : CircuitOT r k fg ImageST ImageResponse) (hcorrect : p.outer.Correct)
    (a0 : ℚ) (kappa : Nat) (ha : 0<a0) (hk : 0<kappa)
    (pub : OriginalPublic g N keyWidth) :
    ((p.toQuantum.compileTest imageOT a0 kappa ha hk).law
      (encodeOriginalPublic g N keyWidth pub)).map (fun y => y 0) =
      PublicExtraction.test (EncodedOriginalPublicT.typedH g N p.adversary.law)
        (EncodedOriginalPublicT.experiment g N (p.outer.toOT hcorrect) imageOT p.gcIO.law p.toQuantum.rawDecode)
        (EncodedOriginalPublicT.probes g N (p.outer.toOT hcorrect) imageOT p.gcIO.law)
        (ConcretePublicModel.verify g N) a0 kappa pub := by
  have h := p.toQuantum.compileTest_law imageOT hcorrect a0 kappa ha hk pub
  rw [gcIO_kernel] at h
  exact h

end Programs

/-- Source obfuscation is likewise lifted from actual classical algorithm data. -/
def sourceImplementation {descriptionWidth codeWidth : Nat}
    (source : ClassicalOracleBackend.Primitive descriptionWidth codeWidth) :
    QuantumOracleBackend.Primitive descriptionWidth codeWidth :=
  QuantumOracleBackend.fromClassical source

@[simp] theorem sourceImplementation_law {descriptionWidth codeWidth : Nat}
    (source : ClassicalOracleBackend.Primitive descriptionWidth codeWidth) (bits : Bits descriptionWidth) :
    (sourceImplementation source).law bits = source.law bits :=
  QuantumOracleBackend.fromClassical_law source bits

end NuSeal.EncodedOriginalClassicalCrypto
