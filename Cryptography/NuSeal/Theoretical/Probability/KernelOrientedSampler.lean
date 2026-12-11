import Theoretical.Recovery.OrientedKEExtraction
import Theoretical.Primitives.KEConstruction

namespace NuSeal
namespace KernelOrientedSampler

open FiniteRealLaw
open OrientedSampler (Payload Ciphertext)
open OrientedSampler.Experiment (orient slotBit insertedPayload fairBit)

/-- The actual fixed-key experiment is specified by its encryption output
kernel, so finite classical outcomes of QPT encryption and decoding may have
arbitrary real probabilities. The complete honest payload law is retained. -/
structure Experiment (length : Nat) (Cipher : Type*) [Fintype Cipher] where
  payload : Bool → FiniteRealLaw (Payload length)
  enc : Bool → FiniteRealLaw Cipher
  decode : Ciphertext length Cipher → FiniteRealLaw Bool

namespace Experiment

variable {length J : Nat} {Cipher : Type*} [Fintype Cipher]

/-- Actual outer encryption: one independent encryption per payload coordinate. -/
noncomputable def outerLaw (E : Experiment length Cipher) (c : Payload length) :
    FiniteRealLaw (Ciphertext length Cipher) := independent (fun i => E.enc (c i))

noncomputable def decodedLaw (E : Experiment length Cipher) (c : Payload length) :
    FiniteRealLaw Bool := (E.outerLaw c).bind E.decode

/-- Original honest experiment, including every possible noisy payload. -/
noncomputable def honestLaw (E : Experiment length Cipher) (b : Bool) :
    FiniteRealLaw Bool := (E.payload b).bind E.decodedLaw

noncomputable def payloadPairs (E : Experiment length Cipher) :
    FiniteRealLaw (Payload length × Payload length) :=
  (E.payload false).joint (fun _ => E.payload true)

/-- A supplied challenge replaces its coordinate without an encryption call
there. Every other coordinate uses a fresh independent encryption. A padded
slot has no coordinate to replace and does not enlarge the ciphertext. -/
noncomputable def oracleCipherLaw (E : Experiment length Cipher)
    (c₀ c₁ : Payload length) (j : Fin J) (challenge : Cipher) :
    FiniteRealLaw (Ciphertext length Cipher) :=
  independent (fun i => if i.val = j.val then pure challenge
    else E.enc (if i.val < j.val then c₁ i else c₀ i))

noncomputable def oracleLaw (E : Experiment length Cipher)
    (c₀ c₁ : Payload length) (j : Fin J) (challenge : Cipher) : FiniteRealLaw Bool :=
  ((E.oracleCipherLaw c₀ c₁ j challenge).bind E.decode).bind (fun decoded =>
    fairBit.map (fun fair => orient (slotBit c₀ j) (slotBit c₁ j) decoded fair))

/-- The same external-ciphertext test is used for both baselines and all
probes. Payloads, menu choice, unselected ciphertexts, decoder and fair bit
are fresh; the test receives neither a challenge bit nor a witness. -/
noncomputable def commonOracle (E : Experiment length Cipher)
    (J : Nat) [NeZero J] : Test Cipher := fun challenge =>
  E.payloadPairs.bind (fun cs => (uniform (Fin J)).bind
    (fun j => E.oracleLaw cs.1 cs.2 j challenge))

/-- The actual single-KE baseline composition. -/
noncomputable def baselineLaw (E : Experiment length Cipher)
    (J : Nat) [NeZero J] (b : Bool) : FiniteRealLaw Bool :=
  (E.enc b).bind (E.commonOracle J)

/-- Equivalent sampling order: honest payload pair and menu precede the
independent challenge; this definition still uses the direct output kernel. -/
noncomputable def sampledBaselineLaw (E : Experiment length Cipher)
    (J : Nat) [NeZero J] (b : Bool) : FiniteRealLaw Bool :=
  E.payloadPairs.bind (fun cs => (uniform (Fin J)).bind
    (fun j => (E.enc b).bind (E.oracleLaw cs.1 cs.2 j)))

/-- This pair is solely a mathematical coupling used to reuse the established
oriented telescoping proof. Its unused component is NOT sampled by outerLaw
or commonOracle and must not be charged as a runtime encryption call. -/
noncomputable def coupling (E : Experiment length Cipher) : FiniteRealLaw (Cipher × Cipher) :=
  (E.enc false).joint (fun _ => E.enc true)

def select (b : Bool) (pair : Cipher × Cipher) : Cipher := if b then pair.2 else pair.1

/-- A proof representation, not a replacement algorithm or resource model. -/
noncomputable def realization (E : Experiment length Cipher) :
    OrientedSampler.Experiment length (Cipher × Cipher) Cipher where
  payload := E.payload
  keCoins := E.coupling
  encrypt := select
  decode := E.decode

theorem coupling_select (E : Experiment length Cipher) (b : Bool) :
    E.coupling.map (select b) = E.enc b := by
  apply eq_of_expect_eq
  intro f
  cases b <;> simp only [coupling, expect_map, expect_joint, select, Bool.false_eq_true,
    ↓reduceIte, expect_const]

theorem map_constant {A B : Type*} [Fintype A] [Fintype B]
    (μ : FiniteRealLaw A) (b : B) : μ.map (fun _ => b) = pure b := by
  apply eq_of_expect_eq
  intro f
  simp only [expect_map, expect_const, expect_pure]

/-- Exact product-law refinement from the auxiliary coupling to the actual
one-kernel-call-per-coordinate encryption law. -/
theorem realization_outerLaw (E : Experiment length Cipher) (c : Payload length) :
    E.realization.outerLaw c = E.outerLaw c := by
  change (independent (fun _ : Fin length => E.coupling)).map
    (fun coins i => select (c i) (coins i)) = _
  rw [independent_map]
  simp only [coupling_select, outerLaw]

theorem realization_decodedLaw (E : Experiment length Cipher) (c : Payload length) :
    E.realization.decodedLaw c = E.decodedLaw c := by
  change (E.realization.outerLaw c).bind E.decode = _
  rw [realization_outerLaw]
  rfl

/-- Equality is of complete honest laws, not just success-conditioned means. -/
theorem realization_honestLaw (E : Experiment length Cipher) (b : Bool) :
    E.realization.honestLaw b = E.honestLaw b := by
  change (E.payload b).bind E.realization.decodedLaw = _
  unfold honestLaw
  congr 1
  funext c
  exact realization_decodedLaw E c

theorem realization_challengeLaw (E : Experiment length Cipher) (b : Bool) :
    E.realization.challengeLaw b = E.enc b := coupling_select E b

/-- The coupling proof oracle has the direct oracle's actual distribution.
At the selected coordinate its pushed-forward law is a point mass, so no
unused coupled encryption outputs occur in the direct implementation. -/
theorem realization_oracleCipherLaw (E : Experiment length Cipher)
    (c₀ c₁ : Payload length) (j : Fin J) (challenge : Cipher) :
    (E.realization.keCoins.iid length).map
      (E.realization.oracleCiphertext c₀ c₁ j challenge) =
      E.oracleCipherLaw c₀ c₁ j challenge := by
  change (independent (fun _ : Fin length => E.coupling)).map
    (fun coins i => if i.val = j.val then challenge
      else select (if i.val < j.val then c₁ i else c₀ i) (coins i)) = _
  rw [independent_map (fun _ : Fin length => E.coupling)
    (fun i pair => if i.val = j.val then challenge
      else select (if i.val < j.val then c₁ i else c₀ i) pair)]
  unfold oracleCipherLaw
  congr 1
  funext i
  by_cases hij : i.val = j.val
  · simp only [hij, ↓reduceIte, map_constant]
  · simp only [hij, ↓reduceIte, coupling_select]

theorem realization_oracleLaw (E : Experiment length Cipher)
    (c₀ c₁ : Payload length) (j : Fin J) (challenge : Cipher) :
    E.realization.oracleLaw c₀ c₁ j challenge = E.oracleLaw c₀ c₁ j challenge := by
  apply eq_of_expect_eq
  intro f
  unfold OrientedSampler.Experiment.oracleLaw
  rw [realization_oracleCipherLaw]
  simp only [oracleLaw, expect_bind, expect_map, expect_joint, realization]

theorem realization_commonOracle (E : Experiment length Cipher)
    (J : Nat) [NeZero J] : E.realization.commonOracle J = E.commonOracle J := by
  funext challenge
  unfold OrientedSampler.Experiment.commonOracle commonOracle
  simp only [realization_oracleLaw]
  rfl

/-- Independent challenge and internal oracle randomness can be sampled in
 either order. This supplies the concrete single-KE baseline semantics. -/
theorem commonOracle_baseline_eq (E : Experiment length Cipher)
    (J : Nat) [NeZero J] (b : Bool) :
    (E.enc b).bind (E.commonOracle J) = E.sampledBaselineLaw J b := by
  unfold commonOracle sampledBaselineLaw
  rw [bind_comm]
  congr 1
  funext cs
  exact bind_comm _ _ _

theorem realization_baselineLaw (E : Experiment length Cipher)
    (J : Nat) [NeZero J] (b : Bool) :
    E.realization.singleKEBaselineLaw J b = E.baselineLaw J b := by
  rw [← OrientedSampler.Experiment.commonOracle_baseline_eq,
    realization_challengeLaw, realization_commonOracle]
  rfl

/-- Exact oriented P6 for the direct randomized encryption kernel. Neither
an averaging premise nor a correctness event for the noisy payload is used. -/
theorem baseline_gap_eq_twice_advantage (E : Experiment length Cipher)
    (J : Nat) [NeZero J] (h : length ≤ J) :
    (E.baselineLaw J true).testAcceptance id -
      (E.baselineLaw J false).testAcceptance id =
      2 * signedAdvantage (E.honestLaw false) (E.honestLaw true) id / J := by
  simpa only [realization_baselineLaw, realization_honestLaw] using
    E.realization.singleKE_baseline_gap J h

/-- Direct-kernel threshold transfer to exact count sampling. -/
theorem baseline_gap_lower_bound (E : Experiment length Cipher)
    (J : Nat) [NeZero J] (h : length ≤ J) (a₀ : ℝ)
    (ha : a₀ ≤ signedAdvantage (E.honestLaw false) (E.honestLaw true) id) :
    2 * a₀ / J ≤ (E.baselineLaw J true).testAcceptance id -
      (E.baselineLaw J false).testAcceptance id := by
  rw [baseline_gap_eq_twice_advantage E J h]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num))
    (Nat.cast_nonneg J)

noncomputable def queryChallenge {witnessLength : Nat}
    (E : Experiment length Cipher) (probes : Fin witnessLength → FiniteRealLaw Cipher) :
    KE.Query witnessLength → FiniteRealLaw Cipher
  | Sum.inl b => E.enc b
  | Sum.inr j => probes j

noncomputable def queryLaw {witnessLength : Nat}
    (E : Experiment length Cipher) (J : Nat) [NeZero J]
    (probes : Fin witnessLength → FiniteRealLaw Cipher) (query : KE.Query witnessLength) :
    FiniteRealLaw Bool := (E.queryChallenge probes query).bind (E.commonOracle J)

@[simp] theorem queryLaw_baseline {witnessLength : Nat}
    (E : Experiment length Cipher) (J : Nat) [NeZero J]
    (probes : Fin witnessLength → FiniteRealLaw Cipher) (b : Bool) :
    E.queryLaw J probes (Sum.inl b) = E.baselineLaw J b := rfl

theorem realization_queryChallenge {witnessLength : Nat}
    (E : Experiment length Cipher) (probes : Fin witnessLength → FiniteRealLaw Cipher)
    (query : KE.Query witnessLength) :
    E.realization.queryChallenge probes query = E.queryChallenge probes query := by
  cases query with
  | inl b => exact realization_challengeLaw E b
  | inr j => rfl

theorem realization_queryLaw {witnessLength : Nat}
    (E : Experiment length Cipher) (J : Nat) [NeZero J]
    (probes : Fin witnessLength → FiniteRealLaw Cipher) (query : KE.Query witnessLength) :
    E.realization.queryLaw J probes query = E.queryLaw J probes query := by
  simp only [OrientedSampler.Experiment.queryLaw, realization_queryChallenge,
    realization_commonOracle, queryLaw]

/-- Equal endpoint bits erase the decoder result even for arbitrary supplied
ciphertexts. This is a full-law identity, independent of KE correctness. -/
theorem oracleLaw_equal_bits (E : Experiment length Cipher)
    (c₀ c₁ : Payload length) (j : Fin J) (heq : slotBit c₀ j = slotBit c₁ j)
    (challenge : Cipher) : E.oracleLaw c₀ c₁ j challenge = fairBit := by
  apply eq_of_expect_eq
  intro f
  simp only [oracleLaw, expect_bind, expect_map, orient, ite_eq_left heq, expect_const]

/-- Dummy menu slots give the fair law and keep the actual ciphertext length. -/
theorem oracleLaw_dummy (E : Experiment length Cipher)
    (c₀ c₁ : Payload length) (j : Fin J) (hj : length ≤ j.val)
    (challenge : Cipher) : E.oracleLaw c₀ c₁ j challenge = fairBit := by
  apply oracleLaw_equal_bits
  simp only [slotBit, dite_eq_right (not_lt.mpr hj)]

end Experiment

/-- Instantiation from one actual encryption kernel serving the two ordinary
baselines and every witness probe. No deterministic finite randomness
representation or rational-probability hypothesis is required. -/
noncomputable def fromQueries {length witnessLength : Nat} {Cipher : Type*}
    [Fintype Cipher] (payload : Bool → FiniteRealLaw (Payload length))
    (encQuery : KE.Query witnessLength → FiniteRealLaw Cipher)
    (decode : Ciphertext length Cipher → FiniteRealLaw Bool) : Experiment length Cipher where
  payload := payload
  enc := fun b => encQuery (Sum.inl b)
  decode := decode

/-- Every baseline/probe sample is the actual query encryption followed by
exactly the same external-ciphertext oracle. -/
theorem fromQueries_queryLaw {length witnessLength : Nat} {Cipher : Type*}
    [Fintype Cipher] (payload : Bool → FiniteRealLaw (Payload length))
    (encQuery : KE.Query witnessLength → FiniteRealLaw Cipher)
    (decode : Ciphertext length Cipher → FiniteRealLaw Bool)
    (J : Nat) [NeZero J] (query : KE.Query witnessLength) :
    (fromQueries payload encQuery decode).queryLaw J (fun j => encQuery (Sum.inr j)) query =
      (encQuery query).bind ((fromQueries payload encQuery decode).commonOracle J) := by
  cases query <;> rfl

end KernelOrientedSampler

open FiniteRealLaw

/-- Direct-kernel version of the original fixed-key exact-count theorem. The
advantage is measured in the original noisy honest experiment; all queries
run the actual kernel followed by one common external-ciphertext oracle. -/
theorem fixed_key_kernel_oriented_count_success
    {payloadLength witnessLength : Nat} {Cipher : Type*} [Fintype Cipher]
    (E : KernelOrientedSampler.Experiment payloadLength Cipher)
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
    have h := E.baseline_gap_lower_bound J (le_nextPowerOfTwo payloadLength) a0 hadv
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

namespace KE

section ActualEncryption
variable {payloadLength Lw kappa rImg : Nat}
  {OuterRT OuterST OuterK Response ImageK Circuit Out Code : Type*}
  [Fintype OuterST] [Nonempty OuterST] [Fintype Response] [Fintype Code]

/-- The direct outer experiment instantiated with the actual GC plus outer-OT
ciphertext kernel. Its graph and fixed public keys are shared by all queries. -/
noncomputable def orientedExperiment
    (payload : Bool → FiniteRealLaw (OrientedSampler.Payload payloadLength))
    (outer : TwoMessageOT OuterRT OuterST OuterK Response)
    (first : Bool → ImageTape rImg → ImageK)
    (obfuscate : Garbling.Program (Lw + knownCount kappa Lw) (ImageTape rImg) ImageK Circuit Out →
      FiniteRealLaw Code)
    (circuit : Circuit) (keys : Fin Lw → OuterK) (statement : Fin kappa → Bool)
    (decode : OrientedSampler.Ciphertext payloadLength
      (Ciphertext Lw (knownCount kappa Lw) rImg Code Response) → FiniteRealLaw Bool) :
    KernelOrientedSampler.Experiment payloadLength
      (Ciphertext Lw (knownCount kappa Lw) rImg Code Response) :=
  KernelOrientedSampler.fromQueries payload
    (fun query => encryptionLaw outer first obfuscate circuit keys (queryKnownInput statement query))
    decode

/-- A direct equality to the real primitive-derived baseline/probe law. The
only external input to D is one actual KE ciphertext; the right side is the
law to which the primitive endpoint theorem is applied. -/
theorem orientedExperiment_queryLaw
    (payload : Bool → FiniteRealLaw (OrientedSampler.Payload payloadLength))
    (outer : TwoMessageOT OuterRT OuterST OuterK Response)
    (first : Bool → ImageTape rImg → ImageK)
    (obfuscate : Garbling.Program (Lw + knownCount kappa Lw) (ImageTape rImg) ImageK Circuit Out →
      FiniteRealLaw Code)
    (circuit : Circuit) (keys : Fin Lw → OuterK) (statement : Fin kappa → Bool)
    (decode : OrientedSampler.Ciphertext payloadLength
      (Ciphertext Lw (knownCount kappa Lw) rImg Code Response) → FiniteRealLaw Bool)
    (J : Nat) [NeZero J] (query : Query Lw) :
    let E := orientedExperiment payload outer first obfuscate circuit keys statement decode
    E.queryLaw J
      (fun j => encryptionLaw outer first obfuscate circuit keys (queryKnownInput statement (Sum.inr j)))
      query =
      (encryptionLaw outer first obfuscate circuit keys (queryKnownInput statement query)).bind
        (E.commonOracle J) := by
  exact KernelOrientedSampler.fromQueries_queryLaw payload _ decode J query

/-- Exact honest gap for the actual GC plus OT kernel and its one-ciphertext
common oracle. All payload and decoder noise stays in E.honestLaw. -/
theorem orientedExperiment_baseline_gap
    (payload : Bool → FiniteRealLaw (OrientedSampler.Payload payloadLength))
    (outer : TwoMessageOT OuterRT OuterST OuterK Response)
    (first : Bool → ImageTape rImg → ImageK)
    (obfuscate : Garbling.Program (Lw + knownCount kappa Lw) (ImageTape rImg) ImageK Circuit Out →
      FiniteRealLaw Code)
    (circuit : Circuit) (keys : Fin Lw → OuterK) (statement : Fin kappa → Bool)
    (decode : OrientedSampler.Ciphertext payloadLength
      (Ciphertext Lw (knownCount kappa Lw) rImg Code Response) → FiniteRealLaw Bool)
    (J : Nat) [NeZero J] (h : payloadLength ≤ J) :
    let E := orientedExperiment payload outer first obfuscate circuit keys statement decode
    (encryptionLaw outer first obfuscate circuit keys (queryKnownInput statement (Sum.inl true))).kernelAcceptance
        (E.commonOracle J) -
      (encryptionLaw outer first obfuscate circuit keys (queryKnownInput statement (Sum.inl false))).kernelAcceptance
        (E.commonOracle J) =
      2 * signedAdvantage (E.honestLaw false) (E.honestLaw true) id / J := by
  exact KernelOrientedSampler.Experiment.baseline_gap_eq_twice_advantage
    (orientedExperiment payload outer first obfuscate circuit keys statement decode) J h

end ActualEncryption
end KE
end NuSeal
