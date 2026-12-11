import Theoretical.Probability.KernelOrientedSampler
import Theoretical.Encryption.HonestKeyGen

/-!
# The actual public extraction test

H is run once per whole extraction. Every baseline/probe sample subsequently
uses the same fixed public key and decoder state. Only the executable relation
check is exported to the source and OT hybrids, never the semantic good event.
-/
namespace NuSeal.PublicExtraction
open FiniteRealLaw

variable {Pub Desc Cipher : Type*} [fintypePub : Fintype Pub] [fintypeDesc : Fintype Desc] [Fintype Cipher]
  {payloadLength witnessLength : Nat}

abbrev Witness (length : Nat) := Fin length → Bool

def samplesPerQuery (payloadLength witnessLength : Nat) (a0 : ℚ) (kappa : Nat) : Nat :=
  extractorSampleCount (orientedThreshold a0 payloadLength) kappa
    (probeBudgetBits (witnessLength + 2))

/-- The complete context is fixed before fresh samples are generated. -/
noncomputable def run
    (E : Pub × Desc → KernelOrientedSampler.Experiment payloadLength Cipher)
    (probes : Pub × Desc → Fin witnessLength → FiniteRealLaw Cipher)
    (a0 : ℚ) (kappa : Nat) (context : Pub × Desc) : FiniteRealLaw (Witness witnessLength) :=
  (fixedKeySamples
    (fun i => (E context).queryLaw (nextPowerOfTwo payloadLength) (probes context) (indexedKEQuery i))
    (samplesPerQuery payloadLength witnessLength a0 kappa)).map countExtractor

/-- One call to the decoder-preparation kernel, before every extraction batch. -/
noncomputable def extraction
    (H : Pub → FiniteRealLaw Desc)
    (E : Pub × Desc → KernelOrientedSampler.Experiment payloadLength Cipher)
    (probes : Pub × Desc → Fin witnessLength → FiniteRealLaw Cipher)
    (a0 : ℚ) (kappa : Nat) (p : Pub) : FiniteRealLaw (Witness witnessLength) :=
  (H p).bind (fun d => run E probes a0 kappa (p,d))

/-- This is the public randomized Boolean test used by every security hybrid. -/
noncomputable def test
    (H : Pub → FiniteRealLaw Desc)
    (E : Pub × Desc → KernelOrientedSampler.Experiment payloadLength Cipher)
    (probes : Pub × Desc → Fin witnessLength → FiniteRealLaw Cipher)
    (verify : Pub → Witness witnessLength → Bool)
    (a0 : ℚ) (kappa : Nat) : Test Pub := fun p =>
  (extraction H E probes a0 kappa p).map (verify p)

/-- Semantic advantage is used only in the lower-bound proof. -/
def Good
    (E : Pub × Desc → KernelOrientedSampler.Experiment payloadLength Cipher)
    (a0 : ℚ) (context : Pub × Desc) : Prop :=
  (a0 : ℝ) ≤ signedAdvantage ((E context).honestLaw false) ((E context).honestLaw true) id

/-- The strong sender selector precedes the decoder state and every query.
This is an endpoint interface, derived from the primitive theorem separately;
it is not asserted as an axiom or as extraction success. -/
def CommonEndpoints
    (E : Pub × Desc → KernelOrientedSampler.Experiment payloadLength Cipher)
    (probes : Pub × Desc → Fin witnessLength → FiniteRealLaw Cipher)
    (verify : Pub → Witness witnessLength → Bool) (beta : ℝ) : Prop :=
  ∀ p, ∃ selector : Witness witnessLength, ∃ simulator : Option Bool → FiniteRealLaw Cipher,
    ∀ d query,
      |((E (p,d)).queryChallenge (probes (p,d)) query).kernelAcceptance
          ((E (p,d)).commonOracle (nextPowerOfTwo payloadLength)) -
        (simulator (KE.queryOutput (verify p) selector query)).kernelAcceptance
          ((E (p,d)).commonOracle (nextPowerOfTwo payloadLength))| ≤ beta

omit fintypePub fintypeDesc in
theorem run_success_on_good
    [Fintype Pub] [Fintype Desc]
    (E : Pub × Desc → KernelOrientedSampler.Experiment payloadLength Cipher)
    (probes : Pub × Desc → Fin witnessLength → FiniteRealLaw Cipher)
    (verify : Pub → Witness witnessLength → Bool)
    (a0 : ℚ) (kappa : Nat) (beta : ℝ) (ha : 0 < a0) (hk : 0 < kappa)
    (hbeta : beta ≤ (orientedThreshold a0 payloadLength : ℝ) / 16)
    (hendpoints : CommonEndpoints E probes verify beta)
    (context : Pub × Desc) (hgood : Good E a0 context) :
    1 - (1 / 2 : ℝ)^kappa ≤ (run E probes a0 kappa context).prob
      (fun w => verify context.1 w = true) := by
  obtain ⟨selector, simulator, he⟩ := hendpoints context.1
  rw [run, prob_map]
  exact fixed_key_kernel_oriented_count_success (E context) (probes context)
    (verify context.1) selector simulator a0 beta kappa ha hk hgood hbeta (he context.2)

/-- The distribution includes all KeyGen branches and H once, with no
conditioning on Good or on successful inner decryption. -/
theorem public_test_acceptance
    (keyLaw : FiniteRealLaw Pub) (H : Pub → FiniteRealLaw Desc)
    (E : Pub × Desc → KernelOrientedSampler.Experiment payloadLength Cipher)
    (probes : Pub × Desc → Fin witnessLength → FiniteRealLaw Cipher)
    (verify : Pub → Witness witnessLength → Bool) (a0 : ℚ) (kappa : Nat) :
    keyLaw.kernelAcceptance (test H E probes verify a0 kappa) =
      ((freshContext keyLaw H).joint (run E probes a0 kappa)).prob
        (fun out => verify out.1.1 out.2 = true) := by
  simp only [kernelAcceptance_eq, test, extraction, testAcceptance, prob,
    expect_map, expect_bind, freshContext, expect_joint]
  rfl

/-- P1 and exact count concentration connect to the executable public T.
No independence between Good, P, and d is required. -/
theorem public_test_good_mass
    (keyLaw : FiniteRealLaw Pub) (H : Pub → FiniteRealLaw Desc)
    (E : Pub × Desc → KernelOrientedSampler.Experiment payloadLength Cipher)
    (probes : Pub × Desc → Fin witnessLength → FiniteRealLaw Cipher)
    (verify : Pub → Witness witnessLength → Bool)
    (a0 : ℚ) (kappa : Nat) (beta : ℝ) (ha : 0 < a0) (hk : 0 < kappa)
    (hbeta : beta ≤ (orientedThreshold a0 payloadLength : ℝ) / 16)
    (hendpoints : CommonEndpoints E probes verify beta) :
    (freshContext keyLaw H).prob (Good E a0) * (1 - (1 / 2 : ℝ)^kappa) ≤
      keyLaw.kernelAcceptance (test H E probes verify a0 kappa) := by
  rw [public_test_acceptance]
  apply fresh_good_success keyLaw H (run E probes a0 kappa) (Good E a0)
    (fun out => verify out.1.1 out.2 = true) ((1/2 : ℝ)^kappa)
  exact run_success_on_good E probes verify a0 kappa beta ha hk hbeta hendpoints

end NuSeal.PublicExtraction
