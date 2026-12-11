import Theoretical.Transfer.Encoded.EncodedOriginalQuantumPrograms
import Theoretical.Primitives.Interfaces.EncodedOriginalSourceIOTest

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! The original source-iO test is one actual finite quantum program, with
public regeneration using actual fair and honest-OT programs. -/
noncomputable section
namespace NuSeal.EncodedOriginalQuantumPrograms.Programs
open EncodedOracleDAG FiniteRealLaw
open EncodedOriginalPayload hiding Bits

variable {s a m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth : Nat}
  {g : Compiler.EvaluatorGraph s a m}
  (p : Programs g N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth)

def sourceImplementation : QuantumOracleBackend.Implementation
    (EncodedSourceIORegeneration.signature (EncodedOriginalPublicGeneration.tapeWidth g N) keyWidth)
  | .fairTape => QuantumOracleBackend.fairBits (EncodedOriginalPublicGeneration.tapeWidth g N)
  | .receiverFirst => p.outer.receiverFirstQuantum

theorem sourceImplementation_semantics (hcorrect : p.outer.Correct) :
    QuantumOracleBackend.semantics p.sourceImplementation =
      EncodedSourceIORegeneration.primitiveSemantics
        (tape := EncodedOriginalPublicGeneration.tapeWidth g N) (p.outer.toOT hcorrect) := by
  funext op args
  cases op with
  | fairTape => exact QuantumOracleBackend.fairBits_law _ args
  | receiverFirst => exact p.outer.receiverFirstQuantum_law hcorrect args

def compileSourceTest {ImageST ImageResponse : Type*}
    (imageOT : CircuitOT r k fg ImageST ImageResponse)
    (a0 : ℚ) (kappa : Nat) (ha : 0<a0) (hk : 0<kappa) :
    QuantumOracleBackend.Primitive s 1 :=
  QuantumOracleBackend.flatCompile
    (QuantumOracleBackend.sumImplementation p.sourceImplementation p.implementation)
    (EncodedOriginalSourceIOTest.circuit (keyWidth := keyWidth) (codeWidth := codeWidth)
      (responseWidth := responseWidth) (dWidth := dWidth) g N imageOT a0 kappa ha hk)

/-- Original sourceIOTest with its entire regenerated context, not a target
assumption about a source endpoint or an opaque reconstruction operation. -/
theorem compileSourceTest_law {ImageST ImageResponse : Type*}
    [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
    (imageOT : CircuitOT r k fg ImageST ImageResponse) (hcorrect : p.outer.Correct)
    (a0 : ℚ) (kappa : Nat) (ha : 0<a0) (hk : 0<kappa) (code : Bits s) :
    ((p.compileSourceTest imageOT a0 kappa ha hk).law code).map (fun y => y 0) =
    sourceIOTest
      (PublicSourceReduction.rebuild
        (ConcretePublicModel.publicData g N (InnerMatrixScheme.Generated.metadata g N))
        (p.outer.toOT hcorrect).first
        (EncodedOriginalPublicT.typedH g N p.adversary.law)
        (EncodedOriginalPublicT.experiment g N (p.outer.toOT hcorrect) imageOT p.gcIO.law p.rawDecode)
        (EncodedOriginalPublicT.probes g N (p.outer.toOT hcorrect) imageOT p.gcIO.law) a0 kappa)
      (PublicSourceReduction.test (ConcretePublicModel.verify g N)) code := by
  rw [compileSourceTest,QuantumOracleBackend.flatCompile_law,
    QuantumOracleBackend.semantics_sumImplementation,sourceImplementation_semantics _ hcorrect,
    implementation_semantics _ hcorrect]
  exact EncodedOriginalSourceIOTest.testOnBits_eq g N (p.outer.toOT hcorrect) imageOT
    p.gcIO.law p.adversary.law p.rawDecode a0 kappa ha hk code

end NuSeal.EncodedOriginalQuantumPrograms.Programs
