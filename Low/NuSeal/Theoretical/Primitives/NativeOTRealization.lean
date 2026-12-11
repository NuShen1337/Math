import Theoretical.Primitives.NativeOTRefinement

set_option backward.isDefEq.respectTransparency false

/-! # All-input correspondence for the honest OT algorithms

This module builds native honest data from a functional specification and
three checked NAND implementations. It derives perfect correctness and exact
receiver/sender laws from pointwise semantics on the entire fair tapes.
Neither privacy nor functionality is inferred from testing sample runs.
-/
namespace NuSeal.NativeOTRealization
open EncodedOracleDAG FiniteRealLaw EncodedOriginalNativeRoles WrapperResources

structure Specification (r s k v : Nat → Nat) where
  first : ∀ lam, Bool → Bits (r lam) → Bits (k lam)
  send : ∀ lam, Bits (k lam) → (Bool → Bool) → Bits (s lam) → Bits (v lam)
  decode : ∀ lam, Bool → Bits (r lam) → Bits (v lam) → Bool
  correct : ∀ lam b tape payload coins,
    decode lam b tape (send lam (first lam b tape) payload coins) = payload b

structure Realization {r s k v : Nat → Nat} (spec : Specification r s k v) where
  programs : ∀ lam, EncodedOTPrograms.Programs (r lam) (s lam) (k lam) (v lam)
  first_eq : ∀ lam b tape, (programs lam).first b tape = spec.first lam b tape
  send_eq : ∀ lam key payload coins,
    (programs lam).send key payload coins = spec.send lam key payload coins
  decode_eq : ∀ lam b tape response, (programs lam).decode b tape response =
    spec.decode lam b tape response
  r_poly : PolynomiallyBounded r
  s_poly : PolynomiallyBounded s
  k_poly : PolynomiallyBounded k
  v_poly : PolynomiallyBounded v
  first_poly : PolynomiallyBounded (fun lam => (programs lam).firstCircuit.gates)
  send_poly : PolynomiallyBounded (fun lam => (programs lam).senderCircuit.gates)
  decode_poly : PolynomiallyBounded (fun lam => (programs lam).decoderCircuit.gates)

namespace Realization
variable {r s k v : Nat → Nat} {spec : Specification r s k v}

theorem correct (impl : Realization spec) (lam : Nat) : (impl.programs lam).Correct := by
  intro b tape payload coins
  rw [impl.first_eq, impl.send_eq, impl.decode_eq]
  exact spec.correct lam b tape payload coins

def toNative (impl : Realization spec) : OTFamily where
  receiverTape := r
  senderTape := s
  keyWidth := k
  responseWidth := v
  programs := impl.programs
  correct := impl.correct
  receiverTape_poly := impl.r_poly
  senderTape_poly := impl.s_poly
  keyWidth_poly := impl.k_poly
  responseWidth_poly := impl.v_poly
  firstGates_poly := impl.first_poly
  senderGates_poly := impl.send_poly
  decoderGates_poly := impl.decode_poly

noncomputable def reference (impl : Realization spec) :
    NativeOTRefinement.ReferenceLaws impl.toNative where
  receiver lam b := (uniform (Bits (r lam))).map (spec.first lam b)
  sender lam key payload := (uniform (Bits (s lam))).map (spec.send lam key payload)

theorem receiver_law (impl : Realization spec) (lam : Nat) (b : Bool) :
    impl.toNative.receiverLaw lam b = impl.reference.receiver lam b := by
  change (uniform (Bits (r lam))).map ((impl.programs lam).first b) = _
  have h : (impl.programs lam).first b = spec.first lam b := funext (impl.first_eq lam b)
  rw [h]
  rfl

theorem sender_law (impl : Realization spec) (lam : Nat) (key : Bits (k lam))
    (payload : Bool → Bool) :
    (impl.toNative.ot lam).senderLaw key payload = impl.reference.sender lam key payload := by
  change (uniform (Bits (s lam))).map ((impl.programs lam).send key payload) = _
  have h : (impl.programs lam).send key payload = spec.send lam key payload :=
    funext (impl.send_eq lam key payload)
  rw [h]
  rfl

theorem exact_refinement (impl : Realization spec) :
    NativeOTRefinement.Refines impl.toNative impl.reference (fun _ => 0) (fun _ => 0) := by
  constructor
  · intro lam b
    rw [impl.receiver_law]
    exact le_of_eq (totalVariation_self _)
  · intro lam key payload
    rw [impl.sender_law lam key payload]
    exact le_of_eq (totalVariation_self _)

end Realization
end NuSeal.NativeOTRealization
