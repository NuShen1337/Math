import Theoretical.Primitives.EncodedKEHybridReceiverPrepare

/-! Exact accounting of one fresh bit word as hidden tapes, mask, and selected
tapes. The overwritten challenge coordinate is sampled and discarded, exactly
as in ProductHybrid.challengeTest. -/
namespace NuSeal.EncodedKEHybridReceiver
open NandArithmetic GarblingCircuit FiniteRealLaw

theorem expect_fresh_split {a r : Nat}
    (test : (Fin a → Bits r) → Bits a → (Fin a → Bits r) → ℝ) :
    (uniform (Bits (freshLength a r))).expect (fun raw =>
      test (fun i => EncodedKEEncryptionLaw.freshTapes raw i false)
        (EncodedKEEncryptionLaw.freshMask raw)
        (fun i => EncodedKEEncryptionLaw.freshTapes raw i true)) =
      (uniform (Fin a → Bits r)).expect (fun hidden =>
        (uniform (Bits a)).expect (fun mask =>
          (uniform (Fin a → Bits r)).expect (test hidden mask))) := by
  change (uniform (Bits (EncodedKEEncryptionLaw.freshTapeLength a r))).expect (fun raw =>
    test (fun i => EncodedKEEncryptionLaw.freshTapes raw i false) (EncodedKEEncryptionLaw.freshMask raw)
      (fun i => EncodedKEEncryptionLaw.freshTapes raw i true)) = _
  rw [EncodedKEEncryptionLaw.expect_fresh_split (fun mask tapes =>
    test (fun i => tapes i false) mask (fun i => tapes i true))]
  rw [expect_comm (uniform (Fin a → Bits r)) (uniform (Bits a))]
  apply expect_congr
  intro mask
  have h := congrArg (fun law => law.expect (fun tapes => test tapes.1 mask tapes.2))
    (Garbling.split_uniform (RT := Bits r) (fun _ : Fin a => false))
  simpa only [expect_map, expect_joint, Garbling.splitTapes, Equiv.coe_fn_mk, Bool.not_false]
    using h

/-- The bit sampler and the original receiver reduction use exactly the same
complete law, before any endpoint security comparison. -/
theorem raw_receiverTest {a r k fg cg codeWidth : Nat}
    (f : Bounded (1+r) k fg) (c : OptionCircuit a cg) (j : Fin a) (input : Bits a)
    (gcIO : Bits (descriptionLength a r k 2 fg cg) → FiniteRealLaw (Bits codeWidth))
    (test : Test (Garbling.View a (Bits r) (Bits codeWidth))) (challenge : Bits k) :
    (uniform (Bits (freshLength a r))).bind (fun raw =>
      let mask := EncodedKEEncryptionLaw.freshMask raw
      let selected := fun i => EncodedKEEncryptionLaw.freshTapes raw i true
      let hidden := fun i => EncodedKEEncryptionLaw.freshTapes raw i false
      (gcIO (description (optionCode f (.image c mask
        (Garbling.embedImages (first f) input selected
          (Function.update (fun i => Garbling.hiddenEncoder (first f) j.val i (hidden i)) j challenge)))))).bind
        (fun code => test (code, Garbling.selectedLabels (xorMask input mask) selected))) =
      ProductHybrid.challengeTest (uniform (Bits r)) (Garbling.hiddenEncoder (first f) j.val) j
        (Garbling.receiverTest (first f) (fun p => gcIO (description (optionCode f p))) c input test) challenge := by
  apply eq_of_expect_eq
  intro observe
  simp only [ProductHybrid.challengeTest, Garbling.receiverTest, Garbling.receiverView,
    Garbling.publish, expect_bind, expect_map]
  rw [expect_fresh_split (fun hidden mask selected =>
    (gcIO (description (optionCode f (.image c mask
      (Garbling.embedImages (first f) input selected
        (Function.update (fun i => Garbling.hiddenEncoder (first f) j.val i (hidden i)) j challenge)))))).expect
      (fun code => (test (code, Garbling.selectedLabels (xorMask input mask) selected)).expect observe))]
  rw [uniform_pi]
  rfl
end NuSeal.EncodedKEHybridReceiver
