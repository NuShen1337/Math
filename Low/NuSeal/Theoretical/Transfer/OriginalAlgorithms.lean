import Theoretical.Transfer.FiniteMainOutput
import Theoretical.Encryption.InnerMatrixSchemeMetadata

/-! # Original finite M metadata/payload and full KeyGen instantiation

All inner randomness comes from the original finite algorithms, with the
optional reliability repetition chosen as 16(N+1)+1. Private x and inner/outer
receiver tapes are retained on the full side and never placed in public Extra.
Sampler approximation and honest decryption tail bounds are separate from the
source reduction, which measures advantage on this actual noisy distribution.
-/
namespace NuSeal.OriginalAlgorithms
open FiniteRealLaw

variable (N : Nat) (hN : 16 ≤ N) {s m : Nat}
  (g : Compiler.EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)

abbrev repeatCount (N : Nat) := 16*(N+1)+1
noncomputable def payloadLength := repeatCount N * (InnerMatrixScheme.Generated.config g N).payloadLength
abbrev Extra := InnerMatrixScheme.Generated.Extra g N

variable {Desc OuterRT OuterST OuterK Response ImageST ImageResponse Code : Type*}
  [Fintype Desc] [Fintype OuterRT] [Nonempty OuterRT] [Fintype OuterST] [Nonempty OuterST]
  [Fintype OuterK] [Fintype Response] [Fintype ImageST] [Nonempty ImageST]
  [Fintype ImageResponse] [Fintype Code] {r k fg : Nat}

/-- Concrete original algorithms, leaving only the accepted primitive families
and adversary preparation/evaluation as supplied programs. -/
noncomputable def build
    (sourceIO : SourcePaddingCircuit.originalExecutable N hN → FiniteRealLaw (CompiledPublicData.Code s))
    (outer : TwoMessageOT OuterRT OuterST OuterK Response)
    (imageOT : CircuitOT r k fg ImageST ImageResponse)
    (gcIO : ConcreteKEExtraction.GCExecutable g N (payloadLength N hN g) r k fg → FiniteRealLaw Code)
    (prepare : ConcretePublicModel.Public g N (Extra N hN g) OuterK → FiniteRealLaw Desc)
    (decode : ConcretePublicModel.Public g N (Extra N hN g) OuterK → Desc →
      OrientedSampler.Ciphertext (payloadLength N hN g)
        (ConcreteKEExtraction.Cipher g N (payloadLength N hN g) r Code Response) → FiniteRealLaw Bool) :
    FiniteMain.Algorithms N hN g (payloadLength N hN g) r k fg
      (Extra N hN g) Desc OuterRT OuterST OuterK Response ImageST ImageResponse Code where
  sourceIO := sourceIO
  outer := outer
  imageOT := imageOT
  gcIO := gcIO
  metadata := InnerMatrixScheme.Generated.metadata g N
  payload := InnerMatrixScheme.Generated.repeatedPayload g N (repeatCount N)
  prepare := prepare
  decode := decode

abbrev FullSample (OuterRT : Type*) :=
  BinaryWord (SourcePaddingCircuit.originalLength N hN) ×
    (CompiledPublicData.Code s × (CompiledPublicData.Tape g N ×
      (InnerMatrixScheme.KeyTape (InnerMatrixScheme.Generated.config g N) ×
        (Fin (CompiledPublicData.length g N) → OuterRT))))

/-- All full honest branches, including raw point, iO, Comp, M, and OT tapes. -/
noncomputable def fullKeyGen
    (sourceIO : SourcePaddingCircuit.originalExecutable N hN → FiniteRealLaw (CompiledPublicData.Code s)) :
    FiniteRealLaw (FullSample N hN g OuterRT) :=
  (uniform (BinaryWord (SourcePaddingCircuit.originalLength N hN))).bind fun point =>
    (sourceIO ((SourcePaddingCircuit.originalCompiler N hN).compile (.point point))).bind fun code =>
      (uniform (CompiledPublicData.Tape g N)).bind fun compilerTape =>
        (uniform (InnerMatrixScheme.KeyTape (InnerMatrixScheme.Generated.config g N))).bind fun innerTape =>
          ((uniform OuterRT).iid (CompiledPublicData.length g N)).map
            (fun outerTapes => (point,code,compilerTape,innerTape,outerTapes))

/-- Only Q, compiler tape, M public key and the honest OT first messages leave KeyGen. -/
noncomputable def publicProjection (first : Bool → OuterRT → OuterK)
    (sample : FullSample N hN g OuterRT) : ConcretePublicModel.Public g N (Extra N hN g) OuterK :=
  ((sample.2.1, sample.2.2.1,
    InnerMatrixScheme.Generated.publish g N sample.2.1 (sample.2.2.1,sample.2.2.2.1)),
    fun j => first (CompiledSourceRecovery.witness g N sample.1 sample.2.1 sample.2.2.1 j)
      (sample.2.2.2.2 j))

/-- Exact identity to the KeyGen law used by the primitive-derived finite main
theorem; no branch is removed or conditioned on a successful secret. -/
theorem fullKeyGen_public
    (sourceIO : SourcePaddingCircuit.originalExecutable N hN → FiniteRealLaw (CompiledPublicData.Code s))
    (first : Bool → OuterRT → OuterK) :
    (fullKeyGen N hN g (OuterRT := OuterRT) sourceIO).map (publicProjection N hN g first) =
      ((PublicSourceReduction.recipe
        (fun p => sourceIO ((SourcePaddingCircuit.originalCompiler N hN).compile (.point p)))
        (ConcretePublicModel.publicData g N (InnerMatrixScheme.Generated.metadata g N))
        (ConcretePublicModel.witness g N (Extra := Extra N hN g))).receiverExperiment first).realKeyLaw := by
  apply eq_of_expect_eq
  intro test
  simp only [fullKeyGen, publicProjection, expect_map, expect_bind,
    PublicSourceReduction.recipe, HonestKeyGen.Recipe.receiverExperiment,
    ReceiverHybrids.Experiment.realKeyLaw, HonestKeyGen.Recipe.context,
    ConcretePublicModel.publicData, CompiledPublicData.publicData,
    InnerMatrixScheme.Generated.metadata, InnerMatrixScheme.publicKeyLaw,
    InnerMatrixScheme.fullKeyLaw, expect_joint, ConcretePublicModel.witness,
    InnerMatrixScheme.Generated.publish]

/-- The prescribed optional repetition remains odd and strictly positive. -/
theorem repeatCount_odd : Odd (repeatCount N) := by
  exact ⟨8*(N+1), by unfold repeatCount; ring⟩

theorem repeatCount_pos : 0 < repeatCount N := by unfold repeatCount; omega

end NuSeal.OriginalAlgorithms
