import Theoretical.Recovery.PublicExtraction
import Theoretical.Encryption.WrapperResources

/-! The averaged message experiment uses the full honest key/preparation law.
Good-key mass is derived from that very experiment, with no independence of the
good event and no successful-decryption conditioning. -/
noncomputable section
namespace NuSeal.PublicExtraction
open FiniteRealLaw WrapperResources

variable {Pub Desc Cipher : Type*} [Fintype Pub] [Fintype Desc] [Fintype Cipher]
  {payloadLength : Nat}

/-- Random honest message, complete noisy encryption, and fresh decoder output. -/
def honestMessageLaw (E : KernelOrientedSampler.Experiment payloadLength Cipher) :
    FiniteRealLaw (Bool × Bool) :=
  OrientedSampler.Experiment.fairBit.joint E.honestLaw

/-- KeyGen runs in full, H once, then one honest message experiment. -/
def averageMessageLaw (keyLaw : FiniteRealLaw Pub) (H : Pub → FiniteRealLaw Desc)
    (E : Pub × Desc → KernelOrientedSampler.Experiment payloadLength Cipher) :
    FiniteRealLaw (Bool × Bool) :=
  (freshContext keyLaw H).bind (fun context => honestMessageLaw (E context))

def meanAdvantage (keyLaw : FiniteRealLaw Pub) (H : Pub → FiniteRealLaw Desc)
    (E : Pub × Desc → KernelOrientedSampler.Experiment payloadLength Cipher) : ℝ :=
  (freshContext keyLaw H).expect (fun context =>
    signedAdvantage ((E context).honestLaw false) ((E context).honestLaw true) id)

theorem honestMessageLaw_accuracy
    (E : KernelOrientedSampler.Experiment payloadLength Cipher) :
    (honestMessageLaw E).prob (fun out => out.2 = out.1) =
      1/2 + signedAdvantage (E.honestLaw false) (E.honestLaw true) id := by
  have h := OrientedSampler.Experiment.honestAccuracy_eq E.realization
  have he : E.realization.honestLaw = E.honestLaw := by
    funext b
    exact KernelOrientedSampler.Experiment.realization_honestLaw E b
  simpa only [OrientedSampler.Experiment.honestAccuracy,
    OrientedSampler.Experiment.honestMessageLaw,
    he, honestMessageLaw] using h

theorem averageMessageLaw_accuracy (keyLaw : FiniteRealLaw Pub)
    (H : Pub → FiniteRealLaw Desc)
    (E : Pub × Desc → KernelOrientedSampler.Experiment payloadLength Cipher) :
    (averageMessageLaw keyLaw H E).prob (fun out => out.2 = out.1) =
      1/2 + meanAdvantage keyLaw H E := by
  unfold averageMessageLaw
  change ((freshContext keyLaw H).bind _).expect _ = _
  rw [expect_bind]
  change (freshContext keyLaw H).expect
    (fun context => (honestMessageLaw (E context)).prob (fun out => out.2=out.1)) = _
  simp only [honestMessageLaw_accuracy, expect_add, expect_const, meanAdvantage]

theorem meanAdvantage_le_half (keyLaw : FiniteRealLaw Pub)
    (H : Pub → FiniteRealLaw Desc)
    (E : Pub × Desc → KernelOrientedSampler.Experiment payloadLength Cipher) :
    meanAdvantage keyLaw H E ≤ 1/2 := by
  have h := (freshContext keyLaw H).expect_mono (fun context =>
    (signedAdvantage_bounds ((E context).honestLaw false) ((E context).honestLaw true) id).2)
  simpa only [expect_const, meanAdvantage] using h

/-- Both thresholds concern the same actual joint law. The upper bound on
signed advantage follows from normalized output laws, not a new premise. -/
theorem good_mass_of_meanAdvantage (keyLaw : FiniteRealLaw Pub)
    (H : Pub → FiniteRealLaw Desc)
    (E : Pub × Desc → KernelOrientedSampler.Experiment payloadLength Cipher)
    (beta : ℚ) (hbeta : 0<beta)
    (hmean : (beta : ℝ) ≤ meanAdvantage keyLaw H E) :
    (beta : ℝ) ≤ (freshContext keyLaw H).prob (Good E (beta/2)) := by
  have hhalf : (beta : ℝ) ≤ 1/2 := hmean.trans (meanAdvantage_le_half keyLaw H E)
  have h := (freshContext keyLaw H).good_key_mass_of_signedAdvantage
    (fun context => (E context).honestLaw false)
    (fun context => (E context).honestLaw true) (fun _ => id) (beta : ℝ)
    (by exact_mod_cast hbeta) hhalf hmean
  change (beta : ℝ) ≤ (freshContext keyLaw H).prob (fun context =>
    ((beta/2 : ℚ) : ℝ) ≤ signedAdvantage ((E context).honestLaw false) ((E context).honestLaw true) id)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h.2

theorem inverseThreshold_double_coefficient (C d N : Nat) :
    inverseThreshold (2*C) d N = inverseThreshold C d N / 2 := by
  unfold inverseThreshold
  push_cast
  ring

/-- The extraction threshold and useful mass now come directly from a fixed
inverse-polynomial average advantage, without an additional Good-mass premise. -/
theorem good_mass_inverseThreshold (keyLaw : FiniteRealLaw Pub)
    (H : Pub → FiniteRealLaw Desc)
    (E : Pub × Desc → KernelOrientedSampler.Experiment payloadLength Cipher)
    (C d N : Nat) (hC : 0<C)
    (hmean : (inverseThreshold C d N : ℝ) ≤ meanAdvantage keyLaw H E) :
    (inverseThreshold C d N : ℝ) ≤
      (freshContext keyLaw H).prob (Good E (inverseThreshold (2*C) d N)) := by
  rw [inverseThreshold_double_coefficient]
  exact good_mass_of_meanAdvantage keyLaw H E _ (inverseThreshold_pos C d N hC) hmean

end NuSeal.PublicExtraction

#print axioms NuSeal.PublicExtraction.honestMessageLaw
#print axioms NuSeal.PublicExtraction.averageMessageLaw
#print axioms NuSeal.PublicExtraction.meanAdvantage
#print axioms NuSeal.PublicExtraction.honestMessageLaw_accuracy
#print axioms NuSeal.PublicExtraction.averageMessageLaw_accuracy
#print axioms NuSeal.PublicExtraction.meanAdvantage_le_half
#print axioms NuSeal.PublicExtraction.good_mass_of_meanAdvantage
#print axioms NuSeal.PublicExtraction.inverseThreshold_double_coefficient
#print axioms NuSeal.PublicExtraction.good_mass_inverseThreshold
