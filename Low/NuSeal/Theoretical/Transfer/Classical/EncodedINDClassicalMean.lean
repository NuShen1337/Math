import Theoretical.Transfer.Classical.EncodedINDClassicalInversion

/-! The T3 adapter uses the complete original ciphertext law: sample the
honest payload, then every outer encryption, and finally serialize the actual
ciphertext.  All expectations remain under the supplied full KeyGen law. -/
set_option maxHeartbeats 2000000
noncomputable section
namespace NuSeal.EncodedINDClassical
open EncodedOracleDAG FiniteRealLaw QuantumOracleBackend WrapperResources

namespace Honest
variable {p k s L : Nat} {Cipher : Type*} [Fintype Cipher]
  (E : KernelOrientedSampler.Experiment L Cipher)
  (encode : OrientedSampler.Ciphertext L Cipher → Bits k)

/-- Honest payload and every honest outer encryption, with no event filtering. -/
def ciphertextLaw (message : Bool) : FiniteRealLaw (Bits k) :=
  ((E.payload message).bind E.outerLaw).map encode

def freshExperiment (A : Adversary p k s) (flip : Bool) (pub : Bits p) :
    KernelOrientedSampler.Experiment L Cipher where
  payload := E.payload
  enc := E.enc
  decode cipher := ((A.orientedFresh flip).law (Fin.append pub (encode cipher))).map
    (fun bits => bits 0)

theorem freshExperiment_honestLaw (A : Adversary p k s) (flip : Bool) (pub : Bits p)
    (message : Bool) :
    (freshExperiment E encode A flip pub).honestLaw message =
      A.orientedFreshLaw flip pub (ciphertextLaw E encode) message := by
  apply eq_of_expect_eq
  intro test
  simp only [KernelOrientedSampler.Experiment.honestLaw,
    KernelOrientedSampler.Experiment.decodedLaw,
    Adversary.orientedFreshLaw, ciphertextLaw, expect_bind, expect_map,
    freshExperiment, KernelOrientedSampler.Experiment.outerLaw]

theorem signedAdvantage_eq (A : Adversary p k s) (flip : Bool) (pub : Bits p) :
    signedAdvantage ((freshExperiment E encode A flip pub).honestLaw false)
      ((freshExperiment E encode A flip pub).honestLaw true) id =
      if flip then -signedAdvantage (A.indLaw pub (ciphertextLaw E encode) false)
        (A.indLaw pub (ciphertextLaw E encode) true) id
      else signedAdvantage (A.indLaw pub (ciphertextLaw E encode) false)
        (A.indLaw pub (ciphertextLaw E encode) true) id := by
  rw [freshExperiment_honestLaw, freshExperiment_honestLaw]
  exact A.oriented_signed_accuracy_eq_ind flip pub (ciphertextLaw E encode)

end Honest

namespace Average
variable {Pub Desc Cipher : Type*} [Fintype Pub] [Fintype Desc] [Fintype Cipher]
  {p k s L : Nat}
  (keyLaw : FiniteRealLaw Pub) (H : Pub → FiniteRealLaw Desc)
  (base : Pub × Desc → KernelOrientedSampler.Experiment L Cipher)
  (encodePublic : Pub × Desc → Bits p)
  (encodeCipher : OrientedSampler.Ciphertext L Cipher → Bits k)
  (A : Adversary p k s)

def indMean : ℝ :=
  (FiniteRealLaw.freshContext keyLaw H).expect (fun context =>
    signedAdvantage
      (A.indLaw (encodePublic context) (Honest.ciphertextLaw (base context) encodeCipher) false)
      (A.indLaw (encodePublic context) (Honest.ciphertextLaw (base context) encodeCipher) true) id)

def experiments (flip : Bool) (context : Pub × Desc) :
    KernelOrientedSampler.Experiment L Cipher :=
  Honest.freshExperiment (base context) encodeCipher A flip (encodePublic context)

theorem meanAdvantage_eq (flip : Bool) :
    PublicExtraction.meanAdvantage keyLaw H
      (experiments base encodePublic encodeCipher A flip) =
      if flip then -indMean keyLaw H base encodePublic encodeCipher A
      else indMean keyLaw H base encodePublic encodeCipher A := by
  unfold PublicExtraction.meanAdvantage experiments
  simp only [Honest.signedAdvantage_eq]
  cases flip
  · rfl
  · change (FiniteRealLaw.freshContext keyLaw H).expect (fun context => -_) = -_
    unfold indMean expect
    simp only [mul_neg, Finset.sum_neg_distrib]

/-- The sign is fixed for this entire index and therefore shared by all probes. -/
def sign : Bool := decide (indMean keyLaw H base encodePublic encodeCipher A < 0)

theorem oriented_mean_eq_abs :
    PublicExtraction.meanAdvantage keyLaw H
      (experiments base encodePublic encodeCipher A
        (sign keyLaw H base encodePublic encodeCipher A)) =
      |indMean keyLaw H base encodePublic encodeCipher A| := by
  rw [meanAdvantage_eq]
  unfold sign
  by_cases h : indMean keyLaw H base encodePublic encodeCipher A<0
  · simp [h, abs_of_neg h]
  · simp [h, abs_of_nonneg (le_of_not_gt h)]

/-- P9 applied to the very same complete key/description distribution. -/
theorem useful_mass_of_absolute_ind (beta : ℚ) (hbeta : 0<beta)
    (hadv : (beta : ℝ) ≤ |indMean keyLaw H base encodePublic encodeCipher A|) :
    (beta : ℝ) ≤ (FiniteRealLaw.freshContext keyLaw H).prob
      (PublicExtraction.Good
        (experiments base encodePublic encodeCipher A
          (sign keyLaw H base encodePublic encodeCipher A)) (beta/2)) := by
  apply PublicExtraction.good_mass_of_meanAdvantage
  · exact hbeta
  · rw [oriented_mean_eq_abs]
    exact hadv

theorem useful_mass_inverseThreshold (C d N : Nat) (hC : 0<C)
    (hadv : (inverseThreshold C d N : ℝ) ≤ |indMean keyLaw H base encodePublic encodeCipher A|) :
    (inverseThreshold C d N : ℝ) ≤ (FiniteRealLaw.freshContext keyLaw H).prob
      (PublicExtraction.Good
        (experiments base encodePublic encodeCipher A
          (sign keyLaw H base encodePublic encodeCipher A)) (inverseThreshold (2*C) d N)) := by
  rw [PublicExtraction.inverseThreshold_double_coefficient]
  exact useful_mass_of_absolute_ind keyLaw H base encodePublic encodeCipher A _
    (inverseThreshold_pos C d N hC) hadv

end Average
end NuSeal.EncodedINDClassical

#print axioms NuSeal.EncodedINDClassical.Honest.freshExperiment_honestLaw
#print axioms NuSeal.EncodedINDClassical.Average.oriented_mean_eq_abs
#print axioms NuSeal.EncodedINDClassical.Average.useful_mass_inverseThreshold
