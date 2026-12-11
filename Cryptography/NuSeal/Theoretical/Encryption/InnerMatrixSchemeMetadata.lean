import Theoretical.Encryption.InnerMatrixSchemeCompiler
import Theoretical.Transfer.ConcretePublicModel

/-! # Original M metadata specialization for the concrete full KeyGen

Only the M public key is an Extra field. Neither x nor its complete generating
tape is in public metadata. The full law below retains both and proves that
its public marginal is exactly the metadata kernel used by the finite theorem.
-/
namespace NuSeal.InnerMatrixScheme
open FiniteRealLaw

/-- Retain the complete fair-bit tape and x on the private side of the full draw. -/
noncomputable def fullTapeKeyLaw (c : Config)
    (G : Matrix (Fin c.n) (Fin c.k) (ZMod c.q)) (t : Fin c.n → ZMod c.q) :
    FiniteRealLaw (PublicKey c × ((Fin c.m → Bool) × KeyTape c)) :=
  (uniform (KeyTape c)).map (fun tape =>
    ((keyGen c G t tape).1, ((keyGen c G t tape).2, tape)))

/-- No private tape or x is present in the public marginal. -/
theorem fullTapeKeyLaw_public (c : Config)
    (G : Matrix (Fin c.n) (Fin c.k) (ZMod c.q)) (t : Fin c.n → ZMod c.q) :
    (fullTapeKeyLaw c G t).map Prod.fst = publicKeyLaw c G t := by
  apply eq_of_expect_eq
  intro test
  simp only [fullTapeKeyLaw, publicKeyLaw, fullKeyLaw, expect_map]

namespace Generated
variable {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N : Nat)

/-- The sole Extra field is exactly the public M key, with no secret generators. -/
abbrev Extra := PublicKey (config g N)

/-- Point-free conditional metadata kernel for FiniteMain.Algorithms.metadata. -/
noncomputable def metadata (code : Fin s → Bool) (tape : CompilerTape g N) :
    FiniteRealLaw (Extra g N) :=
  publicKeyLaw (config g N) (G g N code tape) (t g N code tape)

/-- The entire full pre-OT draw retains compiler tape, inner tape and x. -/
noncomputable def fullMetadataLaw (code : Fin s → Bool) :
    FiniteRealLaw (CompilerTape g N × (Extra g N ×
      ((Fin (config g N).m → Bool) × KeyTape (config g N)))) :=
  (uniform (CompilerTape g N)).joint (fun tape =>
    fullTapeKeyLaw (config g N) (G g N code tape) (t g N code tape))

/-- Publish compiler tape and M public key only. -/
def metadataProjection (sample : CompilerTape g N × (Extra g N ×
    ((Fin (config g N).m → Bool) × KeyTape (config g N)))) :
    ConcretePublicModel.Data g N (Extra g N) := (sample.1, sample.2.1)

/-- Exact public marginal of all full honest tapes, without rejection or conditioning. -/
theorem fullMetadataLaw_public (code : Fin s → Bool) :
    (fullMetadataLaw g N code).map (metadataProjection g N) =
      ConcretePublicModel.publicData g N (metadata g N) code := by
  apply eq_of_expect_eq
  intro test
  simp only [fullMetadataLaw, metadataProjection, ConcretePublicModel.publicData,
    CompiledPublicData.publicData, metadata, publicKeyLaw, fullKeyLaw, fullTapeKeyLaw,
    expect_map, expect_joint]

/-- A second description: uniform full compiler/inner tapes, then publication. -/
theorem jointTape_public (code : Fin s → Bool) :
    (uniform (Data g N)).map (fun data => (data.1, publish g N code data)) =
      ConcretePublicModel.publicData g N (metadata g N) code := by
  rw [show uniform (Data g N) = (uniform (CompilerTape g N)).joint
    (fun _ => uniform (KeyTape (config g N))) from uniform_prod]
  apply eq_of_expect_eq
  intro test
  simp only [ConcretePublicModel.publicData, CompiledPublicData.publicData,
    metadata, publicKeyLaw, fullKeyLaw, publish, expect_map, expect_joint]

/-- Literal single-inner payload kernel; all finite table noise remains present. -/
noncomputable def payload {Key : Type*}
    («public» : ConcretePublicModel.Public g N (Extra g N) Key) (b : Bool) :
    FiniteRealLaw (Payload (config g N)) := payloadLaw (config g N) «public».1.2.2 b

/-- Literal repeated-inner payload kernel at R times the original block length. -/
noncomputable def repeatedPayload (R : Nat) {Key : Type*}
    («public» : ConcretePublicModel.Public g N (Extra g N) Key) (b : Bool) :
    FiniteRealLaw (RepeatedPayload (config g N) R) :=
  repeatedPayloadLaw (config g N) R «public».1.2.2 b

/-- Changing secrets with all public fields fixed cannot change the payload law. -/
theorem payload_uses_public_key {Key : Type*}
    («public» : ConcretePublicModel.Public g N (Extra g N) Key) (b : Bool) :
    payload g N «public» b = payloadLaw (config g N) «public».1.2.2 b := rfl

end Generated
end NuSeal.InnerMatrixScheme

#print axioms NuSeal.InnerMatrixScheme.fullTapeKeyLaw_public
#print axioms NuSeal.InnerMatrixScheme.Generated.fullMetadataLaw_public
#print axioms NuSeal.InnerMatrixScheme.Generated.jointTape_public
