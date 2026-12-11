import Theoretical.Primitives.OTSupport
import Theoretical.Probability.Isolation

namespace NuSeal
open FiniteRealLaw

namespace Garbling

abbrev Labels (a : Nat) (RT : Type*) := Fin a → Bool × RT

def labelBits {a : Nat} {RT : Type*} (mask : Fin a → Bool) (labels : Labels a RT) :
    Fin a → Bool := fun i => Bool.xor (labels i).1 (mask i)

/-- The complete typed-label verifier; rejecting the parsed label vector is
distinct from every valid circuit output. Raw-format checking is added below. -/
def imageVerifier {a : Nat} {RT K Out : Type*} [DecidableEq K]
    (first : Bool → RT → K) (circuit : (Fin a → Bool) → Out)
    (mask : Fin a → Bool) (images : Fin a → Bool → K) (labels : Labels a RT) : Option Out :=
  if ∀ i, first false (labels i).2 = images i (labelBits mask labels i)
  then some (circuit (labelBits mask labels)) else none

def constantGuard {a : Nat} {RT K Out : Type*} [DecidableEq K]
    (first : Bool → RT → K) (value : Out) (tags : Fin a → Bool)
    (selected : Fin a → RT) (labels : Labels a RT) : Option Out :=
  if ∀ i, (labels i).1 = tags i ∧ first false (labels i).2 = first false (selected i)
  then some value else none

def honestImages {a : Nat} {RT K : Type*} (first : Bool → RT → K)
    (tapes : Fin a → Bool → RT) : Fin a → Bool → K :=
  fun i b => first false (tapes i b)

def honestLabels {a : Nat} {RT : Type*} (input mask : Fin a → Bool)
    (tapes : Fin a → Bool → RT) : Labels a RT :=
  fun i => (Bool.xor (input i) (mask i), tapes i (input i))

theorem honest_label_bits {a : Nat} {RT : Type*}
    (input mask : Fin a → Bool) (tapes : Fin a → Bool → RT) :
    labelBits mask (honestLabels input mask tapes) = input := by
  funext i
  cases h₁ : input i <;> cases h₂ : mask i <;> simp [labelBits, honestLabels, h₁, h₂]

theorem honest_verifier_correct {a : Nat} {RT K Out : Type*} [DecidableEq K]
    (first : Bool → RT → K) (circuit : (Fin a → Bool) → Out)
    (input mask : Fin a → Bool) (tapes : Fin a → Bool → RT) :
    imageVerifier first circuit mask (honestImages first tapes)
      (honestLabels input mask tapes) = some (circuit input) := by
  simp [imageVerifier, honest_label_bits, honestImages, honestLabels]

/-- The hybrid after replacing every unselected image by an OT choice-one
image. Selected labels and their tapes are unchanged. -/
def switchedImages {a : Nat} {RT K : Type*} (first : Bool → RT → K)
    (input : Fin a → Bool) (selected hidden : Fin a → RT) : Fin a → Bool → K :=
  fun i b => if b = input i then first false (selected i) else first true (hidden i)

theorem xor_selected_tag (tag bit mask : Bool) :
    Bool.xor tag mask = bit ↔ tag = Bool.xor bit mask := by
  cases tag <;> cases bit <;> cases mask <;> decide

/-- Finite image-OT support separation forces every accepted label to have
the selected semantics, including adversarially chosen tapes. -/
theorem switched_label_check {a : Nat} {RT K : Type*} [DecidableEq K]
    (first : Bool → RT → K) (hseparated : ∀ r0 r1, first false r0 ≠ first true r1)
    (input mask : Fin a → Bool) (selected hidden : Fin a → RT)
    (labels : Labels a RT) (i : Fin a) :
    first false (labels i).2 = switchedImages first input selected hidden i (labelBits mask labels i) ↔
      (labels i).1 = Bool.xor (input i) (mask i) ∧
        first false (labels i).2 = first false (selected i) := by
  unfold switchedImages
  by_cases hb : labelBits mask labels i = input i
  · rw [ite_eq_left hb]
    have htag := (xor_selected_tag (labels i).1 (input i) (mask i)).mp hb
    simp [htag]
  · rw [ite_eq_right hb]
    have htag : (labels i).1 ≠ Bool.xor (input i) (mask i) := by
      intro h
      exact hb ((xor_selected_tag _ _ _).mpr h)
    simp [hseparated (labels i).2 (hidden i), htag]

/-- Exact all-input equivalence for the iO step, not equivalence merely on
honestly sampled labels. This includes labels with arbitrary receiver tapes. -/
theorem switched_verifier_eq_constant_guard {a : Nat} {RT K Out : Type*}
    [DecidableEq K] (first : Bool → RT → K)
    (hseparated : ∀ r0 r1, first false r0 ≠ first true r1)
    (circuit : (Fin a → Bool) → Out) (input mask : Fin a → Bool)
    (selected hidden : Fin a → RT) :
    imageVerifier first circuit mask (switchedImages first input selected hidden) =
      constantGuard first (circuit input) (fun i => Bool.xor (input i) (mask i)) selected := by
  funext labels
  have hchecks : (∀ i, first false (labels i).2 =
      switchedImages first input selected hidden i (labelBits mask labels i)) ↔
      ∀ i, (labels i).1 = Bool.xor (input i) (mask i) ∧
        first false (labels i).2 = first false (selected i) := by
    apply forall_congr'
    intro i
    exact switched_label_check first hseparated input mask selected hidden labels i
  unfold imageVerifier constantGuard
  simp only [hchecks]
  split
  · rename_i h
    have hbits : labelBits mask labels = input := by
      funext i
      exact (xor_selected_tag _ _ _).mpr (h i).1
    rw [hbits]
  · rfl

/-- A common total parser makes malformed inputs reject on both sides of the
exact equivalence. The parser itself is an explicit algorithmic interface. -/
def parseAndRun {Raw Labels Out : Type*} (parse : Raw → Option Labels)
    (program : Labels → Option Out) (raw : Raw) : Option Out :=
  (parse raw).bind program

theorem switched_raw_verifier_eq {a : Nat} {RT K Out Raw : Type*} [DecidableEq K]
    (parse : Raw → Option (Labels a RT)) (first : Bool → RT → K)
    (hseparated : ∀ r0 r1, first false r0 ≠ first true r1)
    (circuit : (Fin a → Bool) → Out) (input mask : Fin a → Bool)
    (selected hidden : Fin a → RT) :
    parseAndRun parse (imageVerifier first circuit mask
      (switchedImages first input selected hidden)) =
    parseAndRun parse (constantGuard first (circuit input)
      (fun i => Bool.xor (input i) (mask i)) selected) := by
  rw [switched_verifier_eq_constant_guard first hseparated]

end Garbling
end NuSeal
