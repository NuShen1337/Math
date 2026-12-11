import Theoretical.Transfer.CryptographicKernels
import Theoretical.Primitives.OTSupport

namespace NuSeal
open FiniteRealLaw
open scoped BigOperators

namespace TwoMessageOT

variable {RT ST K V : Type*} [Fintype RT] [Nonempty RT] [Fintype K]

/-- The receiver's actual first-message law on a complete fresh honest tape. -/
noncomputable def receiverLaw (ot : TwoMessageOT RT ST K V) (choice : Bool) :
    FiniteRealLaw K := (uniform RT).map (ot.first choice)

/-- Finite-resource receiver security allows randomized/quantum Boolean tests.
The allowed class is explicit and must cover the entire induced reduction. -/
def ReceiverKernelBound (ot : TwoMessageOT RT ST K V)
    (allowed : Test K → Prop) (rho : ℝ) : Prop :=
  KernelComparison allowed rho (ot.receiverLaw false) (ot.receiverLaw true)

end TwoMessageOT

namespace ReceiverHybrids

/-- The private sampling context contains the public fields and a witness.
Only `Pub × (Fin length → Key)` is ever supplied to the public test. -/
structure Experiment (length : Nat) (Pub Tape Key : Type*)
    [Fintype Pub] [Fintype Tape] [Fintype Key] where
  context : FiniteRealLaw (Pub × (Fin length → Bool))
  coins : FiniteRealLaw Tape
  first : Bool → Tape → Key

namespace Experiment

variable {length : Nat} {Pub Tape Key : Type*}
  [Fintype Pub] [Fintype Tape] [Fintype Key]

noncomputable def ofOT {ST V : Type*} [Nonempty Tape]
    (ot : TwoMessageOT Tape ST Key V)
    (context : FiniteRealLaw (Pub × (Fin length → Bool))) :
    Experiment length Pub Tape Key := ⟨context, uniform Tape, ot.first⟩

/-- Exactly the first `stage` receiver choices have been replaced by zero. -/
def choices (stage : Nat) (witness : Fin length → Bool) (i : Fin length) : Bool :=
  if i.val < stage then false else witness i

def encode (E : Experiment length Pub Tape Key) (stage : Nat)
    (witness : Fin length → Bool) : Fin length → Tape → Key :=
  fun i => E.first (choices stage witness i)

/-- The key list uses independently fresh receiver tapes conditional on the
complete context. Publishing discards the witness and every tape. -/
noncomputable def hybridLaw (E : Experiment length Pub Tape Key) (stage : Nat) :
    FiniteRealLaw (Pub × (Fin length → Key)) :=
  E.context.bind (fun c => (ProductHybrid.law E.coins (E.encode stage c.2)).map
    (fun messages => (c.1, messages)))

/-- Honest witness-dependent receiver key generation on the full tape space. -/
noncomputable def realKeyLaw (E : Experiment length Pub Tape Key) :
    FiniteRealLaw (Pub × (Fin length → Key)) :=
  (E.context.joint (fun _ => E.coins.iid length)).map
    (fun ct => (ct.1.1, fun i => E.first (ct.1.2 i) (ct.2 i)))

/-- The simulator needs only the public marginal, and independently generates
zero-choice first messages. It never receives a witness or an honest tape. -/
noncomputable def simulatedKeyLaw (E : Experiment length Pub Tape Key) :
    FiniteRealLaw (Pub × (Fin length → Key)) :=
  (E.context.map Prod.fst).bind (fun pub =>
    (ProductHybrid.law E.coins (fun _ => E.first false)).map (fun messages => (pub, messages)))

@[simp] theorem hybridLaw_zero (E : Experiment length Pub Tape Key) :
    E.hybridLaw 0 = E.realKeyLaw := by
  apply eq_of_expect_eq
  intro f
  simp [hybridLaw, realKeyLaw, expect_bind, expect_map, expect_joint,
    ProductHybrid.law]
  apply E.context.expect_congr
  intro c
  apply (E.coins.iid length).expect_congr
  intro tapes
  apply congrArg (fun keys => f (c.1, keys))
  funext i
  simp [ProductHybrid.vector, encode, choices]

@[simp] theorem hybridLaw_finish (E : Experiment length Pub Tape Key) :
    E.hybridLaw length = E.simulatedKeyLaw := by
  apply eq_of_expect_eq
  intro f
  simp [hybridLaw, simulatedKeyLaw, expect_bind, expect_map,
    ProductHybrid.law]
  apply E.context.expect_congr
  intro c
  apply (E.coins.iid length).expect_congr
  intro tapes
  apply congrArg (fun keys => f (c.1, keys))
  funext i
  simp [ProductHybrid.vector, encode, choices]

@[simp] theorem encode_selected (E : Experiment length Pub Tape Key)
    (witness : Fin length → Bool) (j : Fin length) :
    E.encode j.val witness j = E.first (witness j) := by
  simp [encode, choices]

@[simp] theorem encode_selected_succ (E : Experiment length Pub Tape Key)
    (witness : Fin length → Bool) (j : Fin length) :
    E.encode (j.val + 1) witness j = E.first false := by
  simp [encode, choices]

/-- Adjacent hybrids agree everywhere except the declared selected position. -/
theorem encode_consecutive_off (E : Experiment length Pub Tape Key)
    (witness : Fin length → Bool) (j i : Fin length) (h : i ≠ j) :
    E.encode j.val witness i = E.encode (j.val + 1) witness i := by
  have hij : i.val ≠ j.val := fun heq => h (Fin.ext heq)
  have hlt : (i.val < j.val) = (i.val < j.val + 1) := propext (by omega)
  simp only [encode, choices, hlt]

theorem encode_consecutive_of_false (E : Experiment length Pub Tape Key)
    (witness : Fin length → Bool) (j : Fin length) (h : witness j = false) :
    E.encode j.val witness = E.encode (j.val + 1) witness := by
  funext i
  by_cases hij : i = j
  · subst i; simp [h]
  · exact E.encode_consecutive_off witness j i hij

noncomputable def receiverLaw (E : Experiment length Pub Tape Key) (b : Bool) :
    FiniteRealLaw Key := E.coins.map (E.first b)

/-- The full receiver distinguisher samples its own context and fresh tapes,
then runs the public test. For a zero witness bit it ignores the challenge.
For a one bit it inserts the single challenge into the selected key position.
Neither the challenge bit nor any witness/tape is given to the public test. -/
noncomputable def challengeTest (E : Experiment length Pub Tape Key)
    (j : Fin length) (test : Test (Pub × (Fin length → Key))) : Test Key := fun challenge =>
  E.context.bind (fun c =>
    if c.2 j then
      ProductHybrid.challengeTest E.coins (E.encode j.val c.2) j
        (fun messages => test (c.1, messages)) challenge
    else
      (ProductHybrid.law E.coins (E.encode j.val c.2)).bind
        (fun messages => test (c.1, messages)))

noncomputable def challengeLaw (E : Experiment length Pub Tape Key)
    (j : Fin length) (test : Test (Pub × (Fin length → Key))) (b : Bool) :
    FiniteRealLaw Bool := (E.receiverLaw b).bind (E.challengeTest j test)

theorem hybridLaw_bind (E : Experiment length Pub Tape Key) (stage : Nat)
    (test : Test (Pub × (Fin length → Key))) :
    (E.hybridLaw stage).bind test = E.context.bind (fun c =>
      (ProductHybrid.law E.coins (E.encode stage c.2)).bind
        (fun messages => test (c.1, messages))) := by
  simp only [hybridLaw, FiniteRealLaw.bind_assoc, FiniteRealLaw.bind_map]

/-- A one-choice receiver challenge exactly simulates the previous public
hybrid, as a full output law, including the final randomized/quantum test. -/
theorem challenge_true_eq (E : Experiment length Pub Tape Key)
    (j : Fin length) (test : Test (Pub × (Fin length → Key))) :
    E.challengeLaw j test true = (E.hybridLaw j.val).bind test := by
  unfold challengeLaw challengeTest
  rw [bind_comm, hybridLaw_bind]
  congr 1
  funext c
  cases h : c.2 j with
  | false => simp only [Bool.false_eq_true, ite_false, bind_const]
  | true =>
    simp only [ite_true]
    have he : E.first true = E.encode j.val c.2 j := by simp [h]
    unfold receiverLaw
    rw [he]
    exact ProductHybrid.challenge_simulation E.coins (E.encode j.val c.2) j _

/-- A zero-choice receiver challenge exactly simulates the next public
hybrid. Only one coordinate is changed, and the context law is unchanged. -/
theorem challenge_false_eq (E : Experiment length Pub Tape Key)
    (j : Fin length) (test : Test (Pub × (Fin length → Key))) :
    E.challengeLaw j test false = (E.hybridLaw (j.val + 1)).bind test := by
  unfold challengeLaw challengeTest
  rw [bind_comm, hybridLaw_bind]
  congr 1
  funext c
  cases h : c.2 j with
  | false =>
    simp only [Bool.false_eq_true, ite_false, bind_const]
    rw [E.encode_consecutive_of_false c.2 j h]
  | true =>
    simp only [ite_true]
    rw [ProductHybrid.challengeTest_congr E.coins (E.encode j.val c.2)
      (E.encode (j.val + 1) c.2) j _ (E.encode_consecutive_off c.2 j)]
    have he : E.first false = E.encode (j.val + 1) c.2 j := by simp
    unfold receiverLaw
    rw [he]
    exact ProductHybrid.challenge_simulation E.coins (E.encode (j.val + 1) c.2) j _

/-- One accepted primitive receiver comparison yields an actual adjacent
hybrid bound, provided the entire context/tape/test wrapper is admissible. -/
theorem hybrid_step (E : Experiment length Pub Tape Key)
    (j : Fin length) (test : Test (Pub × (Fin length → Key)))
    (allowed : Test Key → Prop) (rho : ℝ)
    (hprimitive : KernelComparison allowed rho (E.receiverLaw false) (E.receiverLaw true))
    (hadmissible : allowed (E.challengeTest j test)) :
    |(E.hybridLaw (j.val + 1)).kernelAcceptance test -
      (E.hybridLaw j.val).kernelAcceptance test| ≤ rho := by
  have h := hprimitive _ hadmissible
  change |(E.challengeLaw j test false).testAcceptance id -
    (E.challengeLaw j test true).testAcceptance id| ≤ rho at h
  rw [challenge_false_eq, challenge_true_eq] at h
  exact h

/-- KeySim loss is derived from primitive receiver comparisons, never assumed
as an endpoint bound. Each of the `length` keys is replaced exactly once.
Resource membership of every full wrapped test remains an explicit obligation. -/
theorem keySim_bound_sum (E : Experiment length Pub Tape Key)
    (test : Test (Pub × (Fin length → Key))) (allowed : Fin length → Test Key → Prop)
    (rho : Nat → ℝ)
    (hprimitive : ∀ j : Fin length, KernelComparison (allowed j) (rho j.val)
      (E.receiverLaw false) (E.receiverLaw true))
    (hadmissible : ∀ j : Fin length, allowed j (E.challengeTest j test)) :
    |E.realKeyLaw.kernelAcceptance test - E.simulatedKeyLaw.kernelAcceptance test| ≤
      ∑ j ∈ Finset.range length, rho j := by
  have h := finite_hybrid_loss (fun stage => (E.hybridLaw stage).kernelAcceptance test)
    rho length (fun j hj => E.hybrid_step ⟨j, hj⟩ test (allowed ⟨j, hj⟩) (rho j)
      (hprimitive ⟨j, hj⟩) (hadmissible ⟨j, hj⟩))
  simp only [hybridLaw_zero, hybridLaw_finish] at h
  simpa only [abs_sub_comm] using h

/-- The uniform receiver bound costs `length * rho`, with no extra factor
for batches, good events, or the public-test output randomness. -/
theorem keySim_bound (E : Experiment length Pub Tape Key)
    (test : Test (Pub × (Fin length → Key))) (allowed : Test Key → Prop) (rho : ℝ)
    (hprimitive : KernelComparison allowed rho (E.receiverLaw false) (E.receiverLaw true))
    (hadmissible : ∀ j : Fin length, allowed (E.challengeTest j test)) :
    |E.realKeyLaw.kernelAcceptance test - E.simulatedKeyLaw.kernelAcceptance test| ≤
      (length : ℝ) * rho := by
  simpa using E.keySim_bound_sum test (fun _ => allowed) (fun _ => rho)
    (fun _ => hprimitive) hadmissible

/-- Specialization to the accepted OT interface with uniform honest receiver
coins. The hypothesis is precisely receiver security plus wrapper resources. -/
theorem keySim_bound_ofOT {ST V : Type*} [Nonempty Tape]
    (ot : TwoMessageOT Tape ST Key V)
    (context : FiniteRealLaw (Pub × (Fin length → Bool)))
    (test : Test (Pub × (Fin length → Key))) (allowed : Test Key → Prop) (rho : ℝ)
    (hprimitive : ot.ReceiverKernelBound allowed rho)
    (hadmissible : ∀ j : Fin length, allowed ((ofOT ot context).challengeTest j test)) :
    |(ofOT ot context).realKeyLaw.kernelAcceptance test -
      (ofOT ot context).simulatedKeyLaw.kernelAcceptance test| ≤ (length : ℝ) * rho := by
  exact (ofOT ot context).keySim_bound test allowed rho hprimitive hadmissible

end Experiment
end ReceiverHybrids
end NuSeal
