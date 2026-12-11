import Theoretical.Machines.Core.StaticParityModel
import Theoretical.Hierarchy.Advice.AdaptiveParityBits

namespace NPOracle.StaticParity

open AdaptiveParityFlatten

theorem exact_static_readout {q width : Nat} (verify : Fin q → Transcript width → Bool) (output : Transcript q → Bool) :
    parity (verifier verify output) = output (fun i => parity (verify i)) := by
  let e := Equiv.arrowCongr (positionEquiv q width).symm (Equiv.refl Bool)
  let P (bits : BitPosition (fun _ : Fin q => width) → Bool) := checkBits (program verify output) bits = true
  let f : {w : Transcript (arity q width) // verifier verify output w = true} ≃
      {bits : BitPosition (fun _ : Fin q => width) → Bool // P bits} :=
    { toFun := fun w => ⟨e w.val, w.property⟩
      invFun := fun v => ⟨e.symm v.val, by
        change P (e (e.symm v.val))
        rw [e.apply_symm_apply]
        exact v.property⟩
      left_inv := fun w => Subtype.ext (e.symm_apply_apply w.val)
      right_inv := fun v => Subtype.ext (e.apply_symm_apply v.val) }
  have h : eventCount (Transcript (arity q width)) (fun w => verifier verify output w = true) =
      eventCount (BitPosition (fun _ : Fin q => width) → Bool) P := by
    rw [eventCount_card, eventCount_card, Nat.card_congr f]
  have replies : truthfulReplies (program verify output) = fun i => parity (verify i) := by
    funext i
    exact truthful_consistent (program verify output) i
  rw [parity, h]
  change (eventCount (BitPosition (fun _ : Fin q => width) → Bool)
    (fun bits => checkBits (program verify output) bits = true) % 2 == 1) = _
  rw [adaptive_parity_flatten_bits, replies]
  rfl

theorem arity_eq (q width : Nat) : arity q width = q * (width + 2) := by
  unfold arity
  ring

end NPOracle.StaticParity
