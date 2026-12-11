import Theoretical.Probability.FiniteProbability

namespace NuSeal
open FiniteRealLaw

/-- The accepted bit-OT primitive interface. Correctness is exact for every
honest receiver and sender tape. This is a primitive assumption, not an
assumption about the target KE or recovery security. -/
structure TwoMessageOT (ReceiverTape SenderTape FirstMessage Response : Type*) where
  first : Bool → ReceiverTape → FirstMessage
  send : FirstMessage → (Bool → Bool) → SenderTape → Response
  decode : Bool → ReceiverTape → Response → Bool
  correct : ∀ choice receiver payload sender,
    decode choice receiver (send (first choice receiver) payload sender) = payload choice

namespace TwoMessageOT

variable {RT ST K V : Type*} [Fintype ST] [Nonempty ST] [Fintype V]

noncomputable def senderLaw (ot : TwoMessageOT RT ST K V) (k : K)
    (payload : Bool → Bool) : FiniteRealLaw V :=
  (uniform ST).map (ot.send k payload)

/-- A finite-resource sender-security premise with the selector outside the
payload and test quantifiers. `allowed` must be instantiated with the actual
resource class; it is not silently replaced by all (unbounded) tests. -/
def SenderBound (ot : TwoMessageOT RT ST K V)
    (allowed : (V → Bool) → Prop) (rho : ℝ) : Prop :=
  ∀ k, ∃ choice : Bool, ∀ payload payload' : Bool → Bool,
    payload choice = payload' choice → ∀ test : V → Bool, allowed test →
      |(ot.senderLaw k payload).testAcceptance test -
        (ot.senderLaw k payload').testAcceptance test| ≤ rho

theorem honest_decode_acceptance (ot : TwoMessageOT RT ST K V)
    (choice : Bool) (receiver : RT) (payload : Bool → Bool) :
    (ot.senderLaw (ot.first choice receiver) payload).testAcceptance
      (ot.decode choice receiver) = if payload choice then 1 else 0 := by
  unfold senderLaw testAcceptance
  rw [prob_map]
  change (uniform ST).expect _ = _
  have heq : (indicator (fun sender =>
      ot.decode choice receiver (ot.send (ot.first choice receiver) payload sender) = true)) =
        (fun _ : ST => if payload choice then (1 : ℝ) else 0) := by
    funext sender
    simp only [indicator, ot.correct]
  rw [heq, expect_const]

/-- A support collision gives distinguishing advantage one for the decoder
of whichever slot the strong sender property declares hidden. Consequently
the finite image-role condition rho<1 suffices for disjoint supports. -/
theorem first_messages_separated (ot : TwoMessageOT RT ST K V)
    (allowed : (V → Bool) → Prop) (rho : ℝ)
    (hsecurity : ot.SenderBound allowed rho) (hrho : rho < 1)
    (hdecoder : ∀ choice receiver, allowed (ot.decode choice receiver))
    (receiver0 receiver1 : RT) :
    ot.first false receiver0 ≠ ot.first true receiver1 := by
  intro hcollision
  obtain ⟨choice, hchoice⟩ := hsecurity (ot.first false receiver0)
  cases choice with
  | false =>
    have h := hchoice (fun _ => false) id rfl (ot.decode true receiver1)
      (hdecoder true receiver1)
    rw [hcollision, honest_decode_acceptance, honest_decode_acceptance] at h
    norm_num at h
    linarith
  | true =>
    have h := hchoice (fun _ => false) Bool.not rfl (ot.decode false receiver0)
      (hdecoder false receiver0)
    rw [honest_decode_acceptance, honest_decode_acceptance] at h
    norm_num at h
    linarith

theorem first_supports_disjoint (ot : TwoMessageOT RT ST K V)
    (allowed : (V → Bool) → Prop) (rho : ℝ)
    (hsecurity : ot.SenderBound allowed rho) (hrho : rho < 1)
    (hdecoder : ∀ choice receiver, allowed (ot.decode choice receiver)) :
    Disjoint (Set.range (ot.first false)) (Set.range (ot.first true)) := by
  rw [Set.disjoint_left]
  rintro k ⟨r0, rfl⟩ ⟨r1, h⟩
  exact ot.first_messages_separated allowed rho hsecurity hrho hdecoder r0 r1 h.symm

end TwoMessageOT
end NuSeal
