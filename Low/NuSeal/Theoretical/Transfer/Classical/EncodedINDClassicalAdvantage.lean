import Theoretical.Transfer.Classical.EncodedINDClassicalLaws

/-! Ordinary classical two-stage IND, using the actual classical compiler.
The state law below is legal because every retained state bit is classical. -/
set_option maxHeartbeats 2000000
noncomputable section
namespace NuSeal.EncodedINDClassical
open EncodedOracleDAG FiniteRealLaw WrapperResources EncodedINDTwoStage

def postLaw (m0 m1 : Bool) (guess : FiniteRealLaw Bool) : FiniteRealLaw Bool :=
  guess.bind (fun g => (uniform Bool).map (fun fair =>
    outputBit (EncodedINDTwoStage.Adversary.triple m0 m1 g) fair))

theorem acceptance_bitValue (mu : FiniteRealLaw Bool) :
    mu.testAcceptance id = mu.expect bitValue := by
  unfold testAcceptance prob
  apply expect_congr
  intro b
  exact indicator_bitValue b

theorem postLaw_acceptance (m0 m1 : Bool) (guess : FiniteRealLaw Bool) :
    (postLaw m0 m1 guess).testAcceptance id =
      if m0=m1 then 1/2 else if m0 then 1-guess.testAcceptance id else guess.testAcceptance id := by
  rw [acceptance_bitValue]
  simp only [postLaw, expect_bind, expect_map, fair_output_acceptance]
  cases m0 <;> cases m1 <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, expect_const]
  · rw [acceptance_bitValue]
    rfl
  · have h : (fun b : Bool => if b then bitValue false else bitValue true) =
        (fun b => 1-bitValue b) := by funext b; cases b <;> norm_num [bitValue]
    rw [h, expect_sub, expect_const, acceptance_bitValue]

theorem branch_signed (m0 m1 : Bool) (mu : Bool → FiniteRealLaw Bool) :
    signedAdvantage (postLaw m0 m1 (mu false)) (postLaw m0 m1 (mu true)) id =
      signedAdvantage (mu m0) (mu m1) id := by
  unfold signedAdvantage
  rw [postLaw_acceptance, postLaw_acceptance]
  cases m0 <;> cases m1 <;> simp

theorem mixture_signed {S : Type*} [Fintype S] (mu : FiniteRealLaw S)
    (k0 k1 : S → FiniteRealLaw Bool) :
    signedAdvantage (mu.bind k0) (mu.bind k1) id =
      mu.expect (fun s => signedAdvantage (k0 s) (k1 s) id) := by
  unfold signedAdvantage testAcceptance prob
  rw [expect_bind, expect_bind]
  simp only [div_eq_mul_inv, expect_mul_const, expect_sub]

namespace Adversary
variable {p k s : Nat} (A : Adversary p k s)

theorem freshLaw_eq_first (pub : Bits p) (enc : Bool → FiniteRealLaw (Bits k))
    (plaintext : Bool) :
    A.freshLaw pub enc plaintext =
      (A.first.law pub).bind (fun state =>
        postLaw (state 0) (state 1) (A.secondLaw pub state enc plaintext)) := by
  apply eq_of_expect_eq
  intro test
  simp only [freshLaw, expect_bind, expect_map, fresh_law_expect,
    postLaw, secondLaw]
  exact OrientedSampler.Experiment.expect_comm _ _ _

theorem signed_accuracy_eq_ind (pub : Bits p) (enc : Bool → FiniteRealLaw (Bits k)) :
    signedAdvantage (A.freshLaw pub enc false) (A.freshLaw pub enc true) id =
      signedAdvantage (A.indLaw pub enc false) (A.indLaw pub enc true) id := by
  rw [freshLaw_eq_first, freshLaw_eq_first]
  simp only [indLaw, mixture_signed, message, Bool.false_eq_true, ↓reduceIte]
  apply expect_congr
  intro state
  exact branch_signed (state 0) (state 1) (A.secondLaw pub state enc)

end Adversary
end NuSeal.EncodedINDClassical

#print axioms NuSeal.EncodedINDClassical.Adversary.signed_accuracy_eq_ind
