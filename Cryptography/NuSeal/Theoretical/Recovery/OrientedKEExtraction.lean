import Theoretical.Transfer.CryptographicKernels
import Theoretical.Primitives.KEEndpoints
import Theoretical.Probability.FixedKeyConcentration
import Theoretical.Probability.IsolationMenu

namespace NuSeal
open FiniteRealLaw

instance nextPowerOfTwo_neZero (n : Nat) : NeZero (nextPowerOfTwo n) :=
  ⟨Nat.ne_of_gt (nextPowerOfTwo_pos n)⟩

namespace OrientedSampler.Experiment

variable {payloadLength J : Nat} {Coin Cipher : Type*}
  [Fintype Coin] [Fintype Cipher]

/-- One common randomized test of a single KE ciphertext. Payloads, uniform
slot, fresh outer coins, decoder state, and orientation coin are all internal
to this test. It receives neither the challenge bit nor a witness. -/
noncomputable def commonOracle (E : Experiment payloadLength Coin Cipher)
    (J : Nat) [NeZero J] : Test Cipher := fun challenge =>
  E.payloadPairs.bind (fun cs => (uniform (Fin J)).bind
    (fun j => E.oracleLaw cs.1 cs.2 j challenge))

/-- The actual baseline experiment is precisely the honest KE challenge
followed by the one common test, as required for primitive endpoint reductions. -/
theorem commonOracle_baseline_eq (E : Experiment payloadLength Coin Cipher)
    (J : Nat) [NeZero J] (b : Bool) :
    (E.challengeLaw b).bind (E.commonOracle J) = E.singleKEBaselineLaw J b := by
  apply eq_of_expect_eq
  intro test
  simp only [expect_bind, commonOracle, singleKEBaselineLaw, singleKECoordinateLaw,
    expect_map, expect_joint]
  calc
    _ = E.payloadPairs.expect (fun cs =>
        (E.challengeLaw b).expect (fun challenge =>
          (uniform (Fin J)).expect (fun j => (E.oracleLaw cs.1 cs.2 j challenge).expect test))) :=
      FiniteRealLaw.expect_comm _ _ _
    _ = _ := by
      apply expect_congr
      intro cs
      exact FiniteRealLaw.expect_comm _ _ _

noncomputable def queryChallenge {witnessLength : Nat}
    (E : Experiment payloadLength Coin Cipher) (probes : Fin witnessLength → FiniteRealLaw Cipher) :
    KE.Query witnessLength → FiniteRealLaw Cipher
  | Sum.inl b => E.challengeLaw b
  | Sum.inr j => probes j

noncomputable def queryLaw {witnessLength : Nat}
    (E : Experiment payloadLength Coin Cipher) (J : Nat) [NeZero J]
    (probes : Fin witnessLength → FiniteRealLaw Cipher) (query : KE.Query witnessLength) :
    FiniteRealLaw Bool := (E.queryChallenge probes query).bind (E.commonOracle J)

theorem queryLaw_baseline {witnessLength : Nat}
    (E : Experiment payloadLength Coin Cipher) (J : Nat) [NeZero J]
    (probes : Fin witnessLength → FiniteRealLaw Cipher) (b : Bool) :
    E.queryLaw J probes (Sum.inl b) = E.singleKEBaselineLaw J b :=
  E.commonOracle_baseline_eq J b

end OrientedSampler.Experiment

def indexedKEQuery {length : Nat} (i : Fin (length + 2)) : KE.Query length :=
  if h0 : i.val = 0 then Sum.inl false
  else if h1 : i.val = 1 then Sum.inl true
  else Sum.inr ⟨i.val - 2, by omega⟩

@[simp] theorem indexedKEQuery_zero (length : Nat) :
    indexedKEQuery (baselineZero length) = Sum.inl false := by
  simp [indexedKEQuery, baselineZero]

@[simp] theorem indexedKEQuery_one (length : Nat) :
    indexedKEQuery (baselineOne length) = Sum.inl true := by
  simp [indexedKEQuery, baselineOne]

@[simp] theorem indexedKEQuery_probe {length : Nat} (j : Fin length) :
    indexedKEQuery (witnessProbe j) = Sum.inr j := by
  simp [indexedKEQuery, witnessProbe,
    show j.val + 2 ≠ 1 by omega]

/-- Known rational threshold after the ORIGINAL dyadic payload menu. This does
not impose rationality on any encryption or quantum measurement probability. -/
def orientedThreshold (a0 : ℚ) (payloadLength : Nat) : ℚ :=
  2 * a0 / nextPowerOfTwo payloadLength

theorem orientedThreshold_pos (a0 : ℚ) (payloadLength : Nat) (ha : 0 < a0) :
    0 < orientedThreshold a0 payloadLength := by
  unfold orientedThreshold
  have hJ : (0 : ℚ) < nextPowerOfTwo payloadLength := by
    exact_mod_cast nextPowerOfTwo_pos payloadLength
  positivity

/-- Original-payload advantage, the actual external-challenge oracle, common
KE simulator endpoints, and exact count sampling are now a single proved
fixed-key chain. Neither a hybrid averaging identity, baseline-gap premise,
independent per-query failure charge, nor concentration premise is assumed. -/
theorem fixed_key_oriented_count_success
    {payloadLength witnessLength : Nat} {Coin Cipher : Type*}
    [Fintype Coin] [Fintype Cipher]
    (E : OrientedSampler.Experiment payloadLength Coin Cipher)
    (probes : Fin witnessLength → FiniteRealLaw Cipher)
    (verify : (Fin witnessLength → Bool) → Bool) (selector : Fin witnessLength → Bool)
    (simulator : Option Bool → FiniteRealLaw Cipher)
    (a0 : ℚ) (beta : ℝ) (kappa : Nat) (ha : 0 < a0) (hk : 0 < kappa)
    (hadv : (a0 : ℝ) ≤ signedAdvantage (E.honestLaw false) (E.honestLaw true) id)
    (hbeta : beta ≤ (orientedThreshold a0 payloadLength : ℝ) / 16)
    (hendpoint : ∀ query,
      |(E.queryChallenge probes query).kernelAcceptance (E.commonOracle (nextPowerOfTwo payloadLength)) -
        (simulator (KE.queryOutput verify selector query)).kernelAcceptance
          (E.commonOracle (nextPowerOfTwo payloadLength))| ≤ beta) :
    let zeta := orientedThreshold a0 payloadLength
    let K := fun i => E.queryLaw (nextPowerOfTwo payloadLength) probes (indexedKEQuery i)
    let n := extractorSampleCount zeta kappa (probeBudgetBits (witnessLength + 2))
    1 - (1 / 2 : ℝ) ^ kappa ≤
      (fixedKeySamples K n).prob (fun samples => verify (countExtractor samples) = true) := by
  let J := nextPowerOfTwo payloadLength
  let zeta := orientedThreshold a0 payloadLength
  let K := fun i => E.queryLaw J probes (indexedKEQuery i)
  have hgap : (zeta : ℝ) ≤ (K (baselineOne witnessLength)).testAcceptance id -
      (K (baselineZero witnessLength)).testAcceptance id := by
    simp only [K, indexedKEQuery_one, indexedKEQuery_zero, E.queryLaw_baseline]
    have h := E.singleKE_baseline_gap_lower_bound J (le_nextPowerOfTwo payloadLength) a0 hadv
    simpa only [zeta, orientedThreshold, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat,
      Rat.cast_natCast] using h
  have hbounds := KE.shared_selector_mean_bounds verify selector (E.queryLaw J probes)
    (fun value => (simulator value).bind (E.commonOracle J)) id beta hendpoint
  apply fixed_key_count_success K verify selector zeta beta kappa
    (orientedThreshold_pos a0 payloadLength ha) hk hgap hbeta
  · simpa only [K, indexedKEQuery_one, indexedKEQuery_zero] using hbounds.1
  · intro j hj
    have h := hbounds.2 j hj
    cases hbit : selector j <;> simpa [K, hbit] using h

end NuSeal
