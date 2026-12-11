import Theoretical.Primitives.ReceiverHybrids
import Theoretical.Source.SourceObfuscation

namespace NuSeal
open FiniteRealLaw

namespace HonestKeyGen

/-- The pre-OT honest generation recipe. The fresh public-generation kernel
depends on Q only, not on the planted point. The point is used solely by Fwd
to construct the private witness. `publish` does not receive that point. -/
structure Recipe (ell witnessLength : Nat) (Code Data Pub : Type*)
    [Fintype Code] [Fintype Data] where
  pointCode : BinaryWord ell → FiniteRealLaw Code
  publicData : Code → FiniteRealLaw Data
  publish : Code → Data → Pub
  witness : BinaryWord ell → Code → Data → (Fin witnessLength → Bool)

namespace Recipe

variable {ell witnessLength : Nat} {Code Data Pub RT Key : Type*}
  [Fintype Code] [Fintype Data] [Fintype Pub] [Fintype RT] [Nonempty RT] [Fintype Key]

/-- Every raw point, including noncanonical source encodings, is sampled.
No rejection or conditioning on witness validity occurs in this law. -/
noncomputable def context (R : Recipe ell witnessLength Code Data Pub) :
    FiniteRealLaw (Pub × (Fin witnessLength → Bool)) :=
  (uniform (BinaryWord ell)).bind fun p =>
    (R.pointCode p).bind fun q =>
      (R.publicData q).map (fun data => (R.publish q data, R.witness p q data))

noncomputable def receiverExperiment (R : Recipe ell witnessLength Code Data Pub)
    (first : Bool → RT → Key) : ReceiverHybrids.Experiment witnessLength Pub RT Key :=
  ⟨R.context, uniform RT, first⟩

/-- Full honest sampling before publication, retaining the receiver tapes.
The public projection below erases the point, data secrets, and all tapes. -/
noncomputable def fullLaw (R : Recipe ell witnessLength Code Data Pub) :
    FiniteRealLaw (BinaryWord ell × (Code × (Data × (Fin witnessLength → RT)))) :=
  (uniform (BinaryWord ell)).bind fun p =>
    (R.pointCode p).bind fun q =>
      (R.publicData q).bind fun data =>
        ((uniform RT).iid witnessLength).map (fun tapes => (p, q, data, tapes))

def publicProjection (R : Recipe ell witnessLength Code Data Pub)
    (first : Bool → RT → Key)
    (sample : BinaryWord ell × (Code × (Data × (Fin witnessLength → RT)))) :
    Pub × (Fin witnessLength → Key) :=
  (R.publish sample.2.1 sample.2.2.1,
    fun i => first (R.witness sample.1 sample.2.1 sample.2.2.1 i) (sample.2.2.2 i))

/-- The actual public KeyGen law is exactly the projection of all full honest
tapes, including all Fwd choices. The receiver-hybrid experiment is not an
alternative distribution substituted for honest KeyGen. -/
theorem fullLaw_public_eq (R : Recipe ell witnessLength Code Data Pub)
    (first : Bool → RT → Key) :
    R.fullLaw.map (R.publicProjection first) = (R.receiverExperiment first).realKeyLaw := by
  apply eq_of_expect_eq
  intro test
  simp only [fullLaw, publicProjection, receiverExperiment, context,
    ReceiverHybrids.Experiment.realKeyLaw, expect_map, expect_bind, expect_joint]

/-- KeySim can regenerate everything from the challenge Q and fresh public
randomness, with zero receiver choices; it has no planted-point/witness input. -/
noncomputable def rebuildKeySim (R : Recipe ell witnessLength Code Data Pub)
    (first : Bool → RT → Key) (q : Code) : FiniteRealLaw (Pub × (Fin witnessLength → Key)) :=
  (R.publicData q).bind fun data =>
    (ProductHybrid.law (uniform RT) (fun _ => first false)).map
      (fun keys => (R.publish q data, keys))

/-- Exact uniform-point KeySim law, derived by forgetting the witness rather
than assuming it independent of the public key. -/
theorem simulatedKeyLaw_eq_uniform_points (R : Recipe ell witnessLength Code Data Pub)
    (first : Bool → RT → Key) :
    (R.receiverExperiment first).simulatedKeyLaw =
      (uniform (BinaryWord ell)).bind (fun p => (R.pointCode p).bind (R.rebuildKeySim first)) := by
  apply eq_of_expect_eq
  intro test
  simp only [receiverExperiment, ReceiverHybrids.Experiment.simulatedKeyLaw,
    context, rebuildKeySim, expect_bind, expect_map]

/-- The full honest experiment-to-KeySim loss now comes from primitive
receiver security on the actual context sampler and complete wrapped test. -/
theorem honest_to_keySim_from_receiver_security
    (R : Recipe ell witnessLength Code Data Pub) (first : Bool → RT → Key)
    (test : Test (Pub × (Fin witnessLength → Key)))
    (allowed : Test Key → Prop) (rho : ℝ)
    (hreceiver : KernelComparison allowed rho
      ((uniform RT).map (first false)) ((uniform RT).map (first true)))
    (hadmissible : ∀ j : Fin witnessLength,
      allowed ((R.receiverExperiment first).challengeTest j test)) :
    |(R.fullLaw.map (R.publicProjection first)).kernelAcceptance test -
      ((uniform (BinaryWord ell)).bind
        (fun p => (R.pointCode p).bind (R.rebuildKeySim first))).kernelAcceptance test| ≤
      (witnessLength : ℝ) * rho := by
  rw [R.fullLaw_public_eq, ← R.simulatedKeyLaw_eq_uniform_points]
  exact (R.receiverExperiment first).keySim_bound test allowed rho hreceiver hadmissible

end Recipe
end HonestKeyGen
end NuSeal
