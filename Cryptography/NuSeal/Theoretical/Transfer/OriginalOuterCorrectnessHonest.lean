import Theoretical.Transfer.OriginalOuterCorrectness

/-! # Full honest original decryption law

The private decoder receives the retained point, source code, Comp tape,
inner M key tape and matching outer receiver tapes. Source iO functionality
establishes the honest compiled witness. The exact law below removes only
the perfectly correct outer layer and preserves every inner encryption tape,
including all original finite-table noise and repetition outcomes.
-/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace NuSeal.OriginalOuterCorrectness
open FiniteRealLaw ConcreteKEExtraction OriginalAlgorithms

variable (N : Nat) (hN : 16 ≤ N) {s m : Nat}
    (g : Compiler.EvaluatorGraph s (SourcePaddingCircuit.originalLength N hN) m)
    {OuterRT OuterST OuterK Response ImageST ImageResponse Code : Type*}
    [Fintype OuterRT] [Nonempty OuterRT]
    [Fintype OuterST] [Nonempty OuterST] [Fintype Response] [Fintype Code]
    {r k fg : Nat}

/-- Full KeyGen expressed without discarding any private choices. -/
theorem fullKeyGen_eq_joint
    (sourceIO : SourcePaddingCircuit.originalExecutable N hN → FiniteRealLaw (CompiledPublicData.Code s)) :
    fullKeyGen N hN g (OuterRT := OuterRT) sourceIO =
      (uniform (BinaryWord (SourcePaddingCircuit.originalLength N hN))).joint (fun point =>
        (sourceIO ((SourcePaddingCircuit.originalCompiler N hN).compile (.point point))).joint
          (fun _ => (uniform (CompiledPublicData.Tape g N)).joint (fun _ =>
            (uniform (InnerMatrixScheme.KeyTape (InnerMatrixScheme.Generated.config g N))).joint
              (fun _ => (uniform OuterRT).iid (CompiledPublicData.length g N))))) := by
  apply eq_of_expect_eq
  intro test
  simp only [fullKeyGen, expect_bind, expect_map, expect_joint]

/-- Every supported full honest sample contains a genuinely supported source code. -/
theorem fullKeyGen_source_supported
    (sourceIO : SourcePaddingCircuit.originalExecutable N hN → FiniteRealLaw (CompiledPublicData.Code s))
    (sample : FullSample N hN g OuterRT)
    (hs : 0 < (fullKeyGen N hN g sourceIO).weight sample) :
    0 < (sourceIO ((SourcePaddingCircuit.originalCompiler N hN).compile (.point sample.1))).weight
      sample.2.1 := by
  rw [fullKeyGen_eq_joint] at hs
  have hc := joint_positive_conditional_weight _ _ sample.1 sample.2 hs
  exact joint_positive_first_weight _ _ sample.2.1 sample.2.2 hc

/-- Honest Fwd is computed from the retained original point and actual Comp tape. -/
noncomputable def honestWitness (sample : FullSample N hN g OuterRT) : CompiledPublicData.Witness g N :=
  CompiledSourceRecovery.witness g N sample.1 sample.2.1 sample.2.2.1

/-- The complete inner secret includes x from its independent key tape and z
from the honest compiler Fwd; no arbitrary short solution supplies this pair. -/
noncomputable def honestInnerSecret (sample : FullSample N hN g OuterRT) :
    InnerMatrixScheme.SecretKey (InnerMatrixScheme.Generated.config g N) :=
  InnerMatrixScheme.Generated.secret g N (fun i => SourceEncoding.bitToBool (sample.1 i))
    sample.2.1 (sample.2.2.1,sample.2.2.2.1)

variable (sourceIO : SourcePaddingCircuit.originalExecutable N hN → FiniteRealLaw (CompiledPublicData.Code s))
    (hSource : SourceIOCorrect (SourcePaddingCircuit.originalCompiler N hN).run sourceIO
      (CompiledSourceRecovery.execute g))
    (outer : TwoMessageOT OuterRT OuterST OuterK Response)

-- Preserve the original theorem’s section parameters.
set_option linter.unusedSectionVars false in
include hSource in
/-- Accepted source-iO functionality proves validity of the concrete raw-statement witness. -/
theorem fullKeyGen_witness_valid (sample : FullSample N hN g OuterRT)
    (hs : 0 < (fullKeyGen N hN g sourceIO).weight sample) :
    ConcretePublicModel.verify g N (publicProjection N hN g outer.first sample)
      (honestWitness N hN g sample) = true := by
  exact CompiledSourceRecovery.witness_valid g N sample.1 sample.2.1 sample.2.2.1
    (CompiledPublicStatementHonest.pointCode_accepts g (SourcePaddingCircuit.originalVerify N hN)
      (SourcePaddingCircuit.originalCompiler N hN) sourceIO hSource sample.1 sample.2.1
      (fullKeyGen_source_supported N hN g sourceIO sample hs))

-- Preserve the original theorem’s section parameters.
set_option linter.unusedSectionVars false in
include hSource in
/-- The same full honest key also satisfies the inner matrix relation. -/
theorem fullKeyGen_inner_valid (sample : FullSample N hN g OuterRT)
    (hs : 0 < (fullKeyGen N hN g sourceIO).weight sample) :
    InnerMatrixScheme.ValidKey (InnerMatrixScheme.Generated.config g N)
      (publicProjection N hN g outer.first sample).1.2.2
      (honestInnerSecret N hN g sample) := by
  exact InnerMatrixScheme.Generated.every_tape_valid g N
    (fun i => SourceEncoding.bitToBool (sample.1 i)) sample.2.1
    (sample.2.2.1,sample.2.2.2.1)
    (CompiledPublicStatementHonest.pointCode_accepts g (SourcePaddingCircuit.originalVerify N hN)
      (SourcePaddingCircuit.originalCompiler N hN) sourceIO hSource sample.1 sample.2.1
      (fullKeyGen_source_supported N hN g sourceIO sample hs))

variable (imageOT : CircuitOT r k fg ImageST ImageResponse)
    (gcIO : GCExecutable g N (payloadLength N hN g) r k fg → FiniteRealLaw Code)
    (execute : Code → GarblingCircuit.Raw (arity g N (payloadLength N hN g)) r → Option (Option Bool))

/-- The original public-key encryption: finite repeated M payload, then one
fresh independent concrete KE ciphertext for every one of its bits. -/
noncomputable def encryptionLaw
    («public» : ConcretePublicModel.Public g N (Extra N hN g) OuterK) (b : Bool) :
    FiniteRealLaw (OrientedSampler.Ciphertext (payloadLength N hN g)
      (Cipher g N (payloadLength N hN g) r Code Response)) :=
  (InnerMatrixScheme.Generated.repeatedPayload g N (repeatCount N) «public» b).bind
    (outerLaw g N (payloadLength N hN g) outer imageOT gcIO «public»)

-- Preserve the original theorem’s section parameters.
set_option linter.unusedSectionVars false in
/-- Exact identity to the encryption kernel of `OriginalAlgorithms.build`;
the same C_KE, public statement, compiler layout and independent coins are used. -/
theorem encryptionLaw_eq_build {Desc : Type*} [Fintype Desc] [Fintype OuterK]
    [Fintype ImageST] [Nonempty ImageST] [Fintype ImageResponse]
    (prepare : ConcretePublicModel.Public g N (Extra N hN g) OuterK → FiniteRealLaw Desc)
    (decode : ConcretePublicModel.Public g N (Extra N hN g) OuterK → Desc →
      OrientedSampler.Ciphertext (payloadLength N hN g)
        (Cipher g N (payloadLength N hN g) r Code Response) → FiniteRealLaw Bool)
    («public» : ConcretePublicModel.Public g N (Extra N hN g) OuterK) (d : Desc) (b : Bool) :
    let A := OriginalAlgorithms.build N hN g sourceIO outer imageOT gcIO prepare decode
    encryptionLaw N hN g outer imageOT gcIO «public» b =
      ((A.experiment («public»,d)).payload b).bind (A.experiment («public»,d)).outerLaw := rfl

/-- The actual full secret decoder first checks all outer results, then invokes
the finite inner repetition decoder. Both failure layers remain explicit. -/
noncomputable def honestDecrypt (sample : FullSample N hN g OuterRT)
    (ct : OrientedSampler.Ciphertext (payloadLength N hN g)
      (Cipher g N (payloadLength N hN g) r Code Response)) : Option Bool :=
  (decryptPayload g N (payloadLength N hN g) outer execute (honestWitness N hN g sample)
    sample.2.2.2.2 ct).bind
      (InnerMatrixScheme.repeatDecrypt (InnerMatrixScheme.Generated.config g N)
        (repeatCount N) (honestInnerSecret N hN g sample))

include hSource in
/-- Perfect recovery of every original repeated-inner payload at every supported
full honest key, with the correct matching receiver tapes supplied by KeyGen. -/
theorem fullKeyGen_payload_recovered
    (hGC : Garbling.IOPrimitiveCorrect GarblingCircuit.runOption gcIO execute)
    (sample : FullSample N hN g OuterRT)
    (hs : 0 < (fullKeyGen N hN g sourceIO).weight sample)
    (payload : OrientedSampler.Payload (payloadLength N hN g)) :
    (outerLaw g N (payloadLength N hN g) outer imageOT gcIO
      (publicProjection N hN g outer.first sample) payload).map
        (decryptPayload g N (payloadLength N hN g) outer execute (honestWitness N hN g sample)
          sample.2.2.2.2) = pure (some payload) :=
  decryptPayload_law g N (payloadLength N hN g) outer imageOT gcIO execute hGC
    (publicProjection N hN g outer.first sample) (honestWitness N hN g sample)
    sample.2.2.2.2 rfl (fullKeyGen_witness_valid N hN g sourceIO hSource outer sample hs) payload

include hSource in
/-- Exact conditional full decryption law: only the actual noisy inner decoder
remains. This is an identity of complete laws, not a conditioned success statement. -/
theorem honestDecrypt_law
    (hGC : Garbling.IOPrimitiveCorrect GarblingCircuit.runOption gcIO execute)
    (sample : FullSample N hN g OuterRT)
    (hs : 0 < (fullKeyGen N hN g sourceIO).weight sample) (b : Bool) :
    (encryptionLaw N hN g outer imageOT gcIO
      (publicProjection N hN g outer.first sample) b).map
        (honestDecrypt N hN g outer execute sample) =
      (InnerMatrixScheme.Generated.repeatedPayload g N (repeatCount N)
        (publicProjection N hN g outer.first sample) b).map
          (InnerMatrixScheme.repeatDecrypt (InnerMatrixScheme.Generated.config g N)
            (repeatCount N) (honestInnerSecret N hN g sample)) := by
  apply eq_of_expect_eq
  intro test
  simp only [encryptionLaw, expect_map, expect_bind]
  apply expect_congr
  intro payload
  have h := congrArg (fun law : FiniteRealLaw (Option (OrientedSampler.Payload (payloadLength N hN g))) => law.expect (fun p => test (p.bind
      (InnerMatrixScheme.repeatDecrypt (InnerMatrixScheme.Generated.config g N)
        (repeatCount N) (honestInnerSecret N hN g sample)))))
    (fullKeyGen_payload_recovered N hN g sourceIO hSource outer imageOT gcIO execute hGC sample hs payload)
  simpa only [expect_map, expect_pure, Option.bind_some, honestDecrypt] using h

include hSource in
/-- Parsing and bit recovery introduce no extra reliability loss. The remaining
law is precisely the majority of original finite M decryptions at fresh tapes. -/
theorem honestDecrypt_tape_law
    (hGC : Garbling.IOPrimitiveCorrect GarblingCircuit.runOption gcIO execute)
    (sample : FullSample N hN g OuterRT)
    (hs : 0 < (fullKeyGen N hN g sourceIO).weight sample) (b : Bool) :
    (encryptionLaw N hN g outer imageOT gcIO
      (publicProjection N hN g outer.first sample) b).map
        (honestDecrypt N hN g outer execute sample) =
      (uniform (InnerMatrixScheme.RepeatedTape (InnerMatrixScheme.Generated.config g N) (repeatCount N))).map
        (fun tapes => some (InnerMatrixScheme.majority (fun i =>
          InnerMatrixScheme.decrypt (InnerMatrixScheme.Generated.config g N) (honestInnerSecret N hN g sample)
            (InnerMatrixScheme.encryptTape (InnerMatrixScheme.Generated.config g N)
              (publicProjection N hN g outer.first sample).1.2.2 b (tapes i))))) := by
  rw [honestDecrypt_law N hN g sourceIO hSource outer imageOT gcIO execute hGC sample hs b]
  apply eq_of_expect_eq
  intro test
  simp only [InnerMatrixScheme.Generated.repeatedPayload, InnerMatrixScheme.repeatedPayloadLaw,
    expect_map, InnerMatrixScheme.repeatDecrypt_encrypt _ (InnerMatrixScheme.Generated.config_fits g N)]

/-- Full unconditioned honest decryption, sampling every private KeyGen branch. -/
noncomputable def fullHonestLaw (b : Bool) : FiniteRealLaw (Option Bool) :=
  (fullKeyGen N hN g sourceIO).bind (fun sample =>
    (encryptionLaw N hN g outer imageOT gcIO (publicProjection N hN g outer.first sample) b).map
      (honestDecrypt N hN g outer execute sample))

include hSource in
/-- The actual full honest scheme equals the average of the exact original
inner repeated decoder over the complete honest key-generation law. -/
theorem fullHonestLaw_inner
    (hGC : Garbling.IOPrimitiveCorrect GarblingCircuit.runOption gcIO execute) (b : Bool) :
    fullHonestLaw N hN g sourceIO outer imageOT gcIO execute b =
      (fullKeyGen N hN g sourceIO).bind (fun sample =>
        (InnerMatrixScheme.Generated.repeatedPayload g N (repeatCount N)
          (publicProjection N hN g outer.first sample) b).map
            (InnerMatrixScheme.repeatDecrypt (InnerMatrixScheme.Generated.config g N)
              (repeatCount N) (honestInnerSecret N hN g sample))) := by
  apply eq_of_expect_eq
  intro test
  simp only [fullHonestLaw, expect_bind]
  apply expect_eq_on_support
  intro sample hs
  rw [honestDecrypt_law N hN g sourceIO hSource outer imageOT gcIO execute hGC sample hs b]

end NuSeal.OriginalOuterCorrectness

#print axioms NuSeal.OriginalOuterCorrectness.fullKeyGen_source_supported
#print axioms NuSeal.OriginalOuterCorrectness.fullKeyGen_witness_valid
#print axioms NuSeal.OriginalOuterCorrectness.fullKeyGen_inner_valid
#print axioms NuSeal.OriginalOuterCorrectness.fullKeyGen_payload_recovered
#print axioms NuSeal.OriginalOuterCorrectness.honestDecrypt_law
#print axioms NuSeal.OriginalOuterCorrectness.honestDecrypt_tape_law
#print axioms NuSeal.OriginalOuterCorrectness.fullHonestLaw_inner
