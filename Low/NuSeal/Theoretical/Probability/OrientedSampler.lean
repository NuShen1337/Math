import Theoretical.Transfer.HybridTelescoping

namespace NuSeal
namespace OrientedSampler

open scoped BigOperators
open FiniteRealLaw

abbrev Payload (length : Nat) := Fin length → Bool
abbrev Ciphertext (length : Nat) (Cipher : Type*) := Fin length → Cipher

/-- All fields belong to one fixed public key and one fixed classical decoder
 description. `payload` is the complete honest, possibly noisy M/ECC output law.
 The decoder is total, also on hybrids that are not codewords. -/
structure Experiment (length : Nat) (Coin Cipher : Type*)
    [Fintype Coin] [Fintype Cipher] where
  payload : Bool → FiniteRealLaw (Payload length)
  keCoins : FiniteRealLaw Coin
  encrypt : Bool → Coin → Cipher
  decode : Ciphertext length Cipher → FiniteRealLaw Bool

namespace Experiment

variable {length J : Nat} {Coin Cipher : Type*} [Fintype Coin] [Fintype Cipher]

/-- Fresh independent KE coins are drawn for the actual payload coordinates;
 padding the coordinate menu does not pad the ciphertext format. -/
def encryptVector (E : Experiment length Coin Cipher) (c : Payload length)
    (coins : Fin length → Coin) : Ciphertext length Cipher :=
  fun i => E.encrypt (c i) (coins i)

noncomputable def outerLaw (E : Experiment length Coin Cipher) (c : Payload length) :
    FiniteRealLaw (Ciphertext length Cipher) :=
  (E.keCoins.iid length).map (E.encryptVector c)

/-- A new decoder invocation is sampled after each newly encrypted vector. -/
noncomputable def decodedLaw (E : Experiment length Coin Cipher) (c : Payload length) :
    FiniteRealLaw Bool :=
  ((E.outerLaw c).joint E.decode).map Prod.snd

/-- Original honest Enc/decoder law, distinct from the derived baseline law. -/
noncomputable def honestLaw (E : Experiment length Coin Cipher) (b : Bool) :
    FiniteRealLaw Bool :=
  ((E.payload b).joint E.decodedLaw).map Prod.snd

noncomputable def payloadPairs (E : Experiment length Coin Cipher) :
    FiniteRealLaw (Payload length × Payload length) :=
  (E.payload false).joint (fun _ => E.payload true)

/-- The first `k` actual coordinates come from the bit-one payload. -/
def hybridPayload (c₀ c₁ : Payload length) (k : Nat) : Payload length :=
  fun i => if i.val < k then c₁ i else c₀ i

/-- Zero-based coordinate menu, including unused dummy slots. -/
def slotBit (c : Payload length) (j : Fin J) : Bool :=
  if h : j.val < length then c ⟨j.val, h⟩ else false

/-- The selected coordinate is the only coordinate using the challenge bit. -/
def insertedPayload (c₀ c₁ : Payload length) (j : Fin J) (b : Bool) : Payload length :=
  fun i => if i.val < j.val then c₁ i else if i.val = j.val then b else c₀ i

/-- The oracle accepts one KE challenge ciphertext. All other ciphertexts are
 freshly generated, while the selected coin slot is unused by the oracle. -/
def oracleCiphertext (E : Experiment length Coin Cipher) (c₀ c₁ : Payload length)
    (j : Fin J) (challenge : Cipher) (coins : Fin length → Coin) :
    Ciphertext length Cipher :=
  fun i => if i.val = j.val then challenge
    else E.encrypt (if i.val < j.val then c₁ i else c₀ i) (coins i)

/-- A selected actual slot is precisely insertion of one fresh KE challenge.
 Independence is supplied by `keCoins.iid length`; the oracle does not use the
 selected coin anywhere else. -/
theorem inserted_encryption (E : Experiment length Coin Cipher)
    (c₀ c₁ : Payload length) (j : Fin J) (h : j.val < length)
    (b : Bool) (coins : Fin length → Coin) :
    E.encryptVector (insertedPayload c₀ c₁ j b) coins =
      E.oracleCiphertext c₀ c₁ j (E.encrypt b (coins ⟨j.val, h⟩)) coins := by
  funext i
  by_cases hij : i.val = j.val
  · have hi : i = (⟨j.val, h⟩ : Fin length) := Fin.ext hij
    subst i
    simp [encryptVector, insertedPayload, oracleCiphertext]
  · simp [encryptVector, insertedPayload, oracleCiphertext, hij]

/-- Reversal is essential. Equal endpoints and dummy slots use a fresh fair bit. -/
def orient (left right decoded fair : Bool) : Bool :=
  if left = right then fair else if left then !decoded else decoded

noncomputable def fairBit : FiniteRealLaw Bool := uniform Bool

noncomputable def coordinateLaw (E : Experiment length Coin Cipher)
    (c₀ c₁ : Payload length) (j : Fin J) (b : Bool) : FiniteRealLaw Bool :=
  ((E.decodedLaw (insertedPayload c₀ c₁ j b)).joint (fun _ => fairBit)).map
    (fun out => orient (slotBit c₀ j) (slotBit c₁ j) out.1 out.2)

/-- Actual finite single-KE baseline experiment: independent honest payloads,
 uniform menu coordinate, fresh outer encryption and decoder invocation, then
 orientation with an independent fair bit. No success conditioning occurs. -/
noncomputable def baselineLaw (E : Experiment length Coin Cipher) (J : Nat)
    [NeZero J] (b : Bool) : FiniteRealLaw Bool :=
  (((E.payloadPairs).joint (fun _ => uniform (Fin J))).joint
    (fun s => E.coordinateLaw s.1.1 s.1.2 s.2 b)).map Prod.snd

noncomputable def hybridMean (E : Experiment length Coin Cipher) (k : Nat) : ℝ :=
  E.payloadPairs.expect (fun cs =>
    (E.decodedLaw (hybridPayload cs.1 cs.2 k)).testAcceptance id)

@[simp] theorem fairBit_acceptance : fairBit.testAcceptance id = (1 / 2 : ℝ) := by
  norm_num [fairBit, testAcceptance, prob, expect, uniform, indicator, Fintype.sum_bool]

/-- Boolean complementation changes acceptance to its complement. -/
theorem acceptance_not (μ : FiniteRealLaw Bool) :
    μ.testAcceptance Bool.not = 1 - μ.testAcceptance id := by
  have h : (fun b : Bool => (!b) = true) = (fun b => ¬ id b = true) := by
    funext b
    cases b <;> simp
  unfold testAcceptance
  rw [h, prob_compl]

/-- The scalar orientation identity is derived from the normalized decoder and
 fair-coin laws, rather than postulated as an averaging equation. -/
theorem oriented_law_acceptance (μ : FiniteRealLaw Bool) (left right : Bool) :
    ((μ.joint (fun _ => fairBit)).map
      (fun out => orient left right out.1 out.2)).testAcceptance id =
      orientedResponse left right (false : Bool) (fun _ => μ.testAcceptance id) := by
  unfold testAcceptance
  rw [prob_map, prob_joint]
  cases left <;> cases right
  · simp only [orient, ↓reduceIte, expect_const, orientedResponse]
    exact fairBit_acceptance
  · simp only [orient, Bool.false_eq_true, ↓reduceIte, Bool.false_eq_true]
    change μ.expect (fun a => fairBit.expect (fun _ => indicator (fun b => b = true) a)) = _
    simp only [expect_const]
    rfl
  · have h := acceptance_not μ
    change μ.expect (fun a => fairBit.expect
      (fun _ => indicator (fun b => b = true) (!a))) = _
    simp only [expect_const]
    change μ.testAcceptance Bool.not = 1 - μ.testAcceptance id
    exact h
  · simp only [orient, ↓reduceIte, expect_const, orientedResponse]
    exact fairBit_acceptance

@[simp] theorem hybridPayload_zero (c₀ c₁ : Payload length) :
    hybridPayload c₀ c₁ 0 = c₀ := by
  funext i
  simp [hybridPayload]

@[simp] theorem hybridPayload_finish (c₀ c₁ : Payload length) (h : length ≤ J) :
    hybridPayload c₀ c₁ J = c₁ := by
  funext i
  simp [hybridPayload, lt_of_lt_of_le i.isLt h]

theorem inserted_left (c₀ c₁ : Payload length) (j : Fin J) :
    insertedPayload c₀ c₁ j (slotBit c₀ j) = hybridPayload c₀ c₁ j.val := by
  funext i
  by_cases hij : i.val = j.val
  · have hj : j.val < length := hij ▸ i.isLt
    have hi : i = (⟨j.val, hj⟩ : Fin length) := Fin.ext hij
    subst i
    simp [insertedPayload, hybridPayload, slotBit, hj]
  · simp [insertedPayload, hybridPayload, hij]

theorem inserted_right (c₀ c₁ : Payload length) (j : Fin J) :
    insertedPayload c₀ c₁ j (slotBit c₁ j) = hybridPayload c₀ c₁ (j.val + 1) := by
  funext i
  by_cases hij : i.val = j.val
  · have hj : j.val < length := hij ▸ i.isLt
    have hi : i = (⟨j.val, hj⟩ : Fin length) := Fin.ext hij
    subst i
    simp [insertedPayload, hybridPayload, slotBit, hj]
  · have hlt : i.val < j.val + 1 ↔ i.val < j.val := by omega
    simp [insertedPayload, hybridPayload, hij, hlt]

/-- Pointwise coordinate gap, valid on every actual payload pair including
 erroneous inner ciphertexts and on every padded dummy coordinate. -/
theorem coordinate_gap (E : Experiment length Coin Cipher)
    (c₀ c₁ : Payload length) (j : Fin J) :
    (E.coordinateLaw c₀ c₁ j true).testAcceptance id -
      (E.coordinateLaw c₀ c₁ j false).testAcceptance id =
    (E.decodedLaw (hybridPayload c₀ c₁ (j.val + 1))).testAcceptance id -
      (E.decodedLaw (hybridPayload c₀ c₁ j.val)).testAcceptance id := by
  simp only [coordinateLaw, oriented_law_acceptance]
  let accept : Bool → ℝ := fun b =>
    (E.decodedLaw (insertedPayload c₀ c₁ j b)).testAcceptance id
  have ho := oriented_coordinate_gap (slotBit c₀ j) (slotBit c₁ j) accept
  change orientedResponse (slotBit c₀ j) (slotBit c₁ j) false (fun _ => accept true) -
    orientedResponse (slotBit c₀ j) (slotBit c₁ j) false (fun _ => accept false) = _
  have heq : ∀ b, orientedResponse (slotBit c₀ j) (slotBit c₁ j) false
      (fun _ => accept b) = orientedResponse (slotBit c₀ j) (slotBit c₁ j) b accept := by
    intro b
    simp [orientedResponse]
  rw [heq, heq, ho]
  simp only [accept, inserted_right, inserted_left]

/-- Finite Fubini for two independently sampled laws. -/
theorem expect_comm {A B : Type*} [Fintype A] [Fintype B]
    (μ : FiniteRealLaw A) (ν : FiniteRealLaw B) (f : A → B → ℝ) :
    μ.expect (fun a => ν.expect (f a)) = ν.expect (fun b => μ.expect (fun a => f a b)) := by
  simp only [expect, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Normalization makes uniform selection exactly division by menu size. -/
theorem expect_uniform_fin (J : Nat) [NeZero J] (f : Fin J → ℝ) :
    (uniform (Fin J)).expect f = (∑ j, f j) / J := by
  simp only [expect, uniform, Fintype.card_fin, ← Finset.mul_sum]
  ring


theorem honestLaw_acceptance (E : Experiment length Coin Cipher) (b : Bool) :
    (E.honestLaw b).testAcceptance id =
      (E.payload b).expect (fun c => (E.decodedLaw c).testAcceptance id) := by
  unfold honestLaw testAcceptance
  rw [prob_map, prob_joint]

/-- The original bit-zero encryption is the first hybrid. -/
theorem hybridMean_zero (E : Experiment length Coin Cipher) :
    E.hybridMean 0 = (E.honestLaw false).testAcceptance id := by
  rw [honestLaw_acceptance]
  simp only [hybridMean, payloadPairs, expect_joint, hybridPayload_zero, expect_const]

/-- Padded menu positions do not change the final honest ciphertext format. -/
theorem hybridMean_finish (E : Experiment length Coin Cipher) (h : length ≤ J) :
    E.hybridMean J = (E.honestLaw true).testAcceptance id := by
  rw [honestLaw_acceptance]
  simp only [hybridMean, payloadPairs, expect_joint, hybridPayload_finish _ _ h,
    expect_const]

/-- The baseline expectation is derived by three finite tower identities and
 independence of the coordinate from the honest payload pair. -/
theorem baselineLaw_acceptance (E : Experiment length Coin Cipher)
    (J : Nat) [NeZero J] (b : Bool) :
    (E.baselineLaw J b).testAcceptance id =
      (uniform (Fin J)).expect (fun j => E.payloadPairs.expect (fun cs =>
        (E.coordinateLaw cs.1 cs.2 j b).testAcceptance id)) := by
  unfold baselineLaw testAcceptance
  rw [prob_map, prob_joint, expect_joint]
  exact expect_comm _ _ _

/-- The formerly assumed average is now the acceptance difference of the
 explicitly constructed finite sampler. -/
theorem baseline_gap_telescope (E : Experiment length Coin Cipher)
    (J : Nat) [NeZero J] :
    (E.baselineLaw J true).testAcceptance id -
      (E.baselineLaw J false).testAcceptance id =
      (E.hybridMean J - E.hybridMean 0) / J := by
  rw [baselineLaw_acceptance, baselineLaw_acceptance, ← expect_sub]
  have hpoint : ∀ j : Fin J,
      E.payloadPairs.expect (fun cs => (E.coordinateLaw cs.1 cs.2 j true).testAcceptance id) -
        E.payloadPairs.expect (fun cs => (E.coordinateLaw cs.1 cs.2 j false).testAcceptance id) =
      E.hybridMean (j.val + 1) - E.hybridMean j.val := by
    intro j
    rw [← expect_sub]
    simp only [hybridMean, ← expect_sub]
    exact E.payloadPairs.expect_congr (fun cs => coordinate_gap E cs.1 cs.2 j)
  rw [(uniform (Fin J)).expect_congr hpoint, expect_uniform_fin]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun k => E.hybridMean (k + 1) - E.hybridMean k) J]
  exact finite_telescope E.hybridMean J

/-- Exact P6 from actual normalized laws. There is no hybrid-average hypothesis,
 inner correctness event, or additional M/ECC error term. -/
theorem baseline_gap (E : Experiment length Coin Cipher)
    (J : Nat) [NeZero J] (h : length ≤ J) :
    (E.baselineLaw J true).testAcceptance id -
      (E.baselineLaw J false).testAcceptance id =
      ((E.honestLaw true).testAcceptance id -
        (E.honestLaw false).testAcceptance id) / J := by
  rw [baseline_gap_telescope, hybridMean_zero, hybridMean_finish E h]

/-- Honest signed decoder advantage is separated from derived baseline means. -/
theorem baseline_gap_eq_twice_advantage (E : Experiment length Coin Cipher)
    (J : Nat) [NeZero J] (h : length ≤ J) :
    (E.baselineLaw J true).testAcceptance id -
      (E.baselineLaw J false).testAcceptance id =
      2 * signedAdvantage (E.honestLaw false) (E.honestLaw true) id / J := by
  rw [baseline_gap E J h]
  unfold signedAdvantage
  ring

/-- Swap an extra random coin with one coordinate of an independent coin table.
 This is an involution, used to prove fresh challenge insertion has the same law. -/
def swapCoin {I R : Type*} [DecidableEq I] (i : I) :
    (R × (I → R)) ≃ (R × (I → R)) where
  toFun z := (z.2 i, Function.update z.2 i z.1)
  invFun z := (z.2 i, Function.update z.2 i z.1)
  left_inv z := by simp [Function.update_idem, Function.update_eq_self]
  right_inv z := by simp [Function.update_idem, Function.update_eq_self]

/-- The coin-swap involution preserves the complete normalized product weight. -/
theorem swapCoin_weight {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R]
    (μ : FiniteRealLaw R) (i : I) (z : R × (I → R)) :
    (μ.joint (fun _ => independent (fun _ : I => μ))).weight (swapCoin i z) =
      (μ.joint (fun _ => independent (fun _ : I => μ))).weight z := by
  simp only [joint, independent, swapCoin, Equiv.coe_fn_mk]
  have hprod : ∏ k, μ.weight (Function.update z.2 i z.1 k) =
      μ.weight z.1 * ∏ k ∈ Finset.univ.erase i, μ.weight (z.2 k) := by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun k => μ.weight (Function.update z.2 i z.1 k)) (Finset.mem_univ i)]
    rw [Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [hprod, ← Finset.mul_prod_erase Finset.univ
    (fun k => μ.weight (z.2 k)) (Finset.mem_univ i)]
  ring

/-- Replacing one table coordinate by an independent fresh challenge coin
 preserves the IID table distribution, proved by a weight-preserving bijection. -/
theorem independent_resample_coordinate {I R : Type*}
    [Fintype I] [DecidableEq I] [Fintype R]
    (μ : FiniteRealLaw R) (i : I) (f : (I → R) → ℝ) :
    μ.expect (fun r => (independent (fun _ : I => μ)).expect
      (fun coins => f (Function.update coins i r))) =
      (independent (fun _ : I => μ)).expect f := by
  let ν := μ.joint (fun _ => independent (fun _ : I => μ))
  have hsum := (swapCoin (R := R) i).sum_comp (fun z => ν.weight z * f z.2)
  have heq : ν.expect (fun z => f (Function.update z.2 i z.1)) =
      ν.expect (fun z => f z.2) := by
    unfold expect
    calc
      _ = ∑ z, ν.weight (swapCoin i z) * f (swapCoin i z).2 := by
        apply Finset.sum_congr rfl
        intro z _
        rw [swapCoin_weight]
        rfl
      _ = _ := hsum
  rw [expect_joint, expect_joint] at heq
  simpa only [expect_const] using heq

/-- Plugging an independently generated challenge is exactly replacement of the
 selected coin; coins at all unselected coordinates remain untouched. -/
theorem oracleCiphertext_resample (E : Experiment length Coin Cipher)
    (c₀ c₁ : Payload length) (j : Fin J) (h : j.val < length)
    (b : Bool) (r : Coin) (coins : Fin length → Coin) :
    E.oracleCiphertext c₀ c₁ j (E.encrypt b r) coins =
      E.encryptVector (insertedPayload c₀ c₁ j b)
        (Function.update coins ⟨j.val, h⟩ r) := by
  funext i
  by_cases hij : i.val = j.val
  · have hi : i = (⟨j.val, h⟩ : Fin length) := Fin.ext hij
    subst i
    simp [oracleCiphertext, encryptVector, insertedPayload]
  · have hne : i ≠ (⟨j.val, h⟩ : Fin length) := fun hi => hij (congrArg Fin.val hi)
    simp [oracleCiphertext, encryptVector, insertedPayload, hij,
      Function.update_of_ne hne]

/-- The externally supplied KE challenge has its own honest finite coin law. -/
noncomputable def challengeLaw (E : Experiment length Coin Cipher) (b : Bool) :
    FiniteRealLaw Cipher := E.keCoins.map (E.encrypt b)

/-- The actual oracle takes a ciphertext, not a challenge bit. Its outer coins,
 fresh decoder call and orientation coin are all sampled independently of it. -/
noncomputable def oracleLaw (E : Experiment length Coin Cipher)
    (c₀ c₁ : Payload length) (j : Fin J) (challenge : Cipher) : FiniteRealLaw Bool :=
  (((((E.keCoins.iid length).map (E.oracleCiphertext c₀ c₁ j challenge)).joint E.decode).map
    Prod.snd).joint (fun _ => fairBit)).map
    (fun out => orient (slotBit c₀ j) (slotBit c₁ j) out.1 out.2)

noncomputable def singleKECoordinateLaw (E : Experiment length Coin Cipher)
    (c₀ c₁ : Payload length) (j : Fin J) (b : Bool) : FiniteRealLaw Bool :=
  ((E.challengeLaw b).joint (E.oracleLaw c₀ c₁ j)).map Prod.snd

/-- Uniform choice of a slot followed by an honest, independently sampled single
 KE challenge. The oracle receives no challenge bit or inner decryption oracle. -/
noncomputable def singleKEBaselineLaw (E : Experiment length Coin Cipher)
    (J : Nat) [NeZero J] (b : Bool) : FiniteRealLaw Bool :=
  (((E.payloadPairs).joint (fun _ => uniform (Fin J))).joint
    (fun s => E.singleKECoordinateLaw s.1.1 s.1.2 s.2 b)).map Prod.snd

/-- Full finite tower expansion of the internal coordinate experiment. -/
theorem coordinateLaw_expect (E : Experiment length Coin Cipher)
    (c₀ c₁ : Payload length) (j : Fin J) (b : Bool) (test : Bool → ℝ) :
    (E.coordinateLaw c₀ c₁ j b).expect test =
      (E.keCoins.iid length).expect (fun coins =>
        (E.decode (E.encryptVector (insertedPayload c₀ c₁ j b) coins)).expect
          (fun decoded => fairBit.expect (fun fair =>
            test (orient (slotBit c₀ j) (slotBit c₁ j) decoded fair)))) := by
  simp only [coordinateLaw, expect_map, expect_joint, decodedLaw, outerLaw]

/-- Full finite tower expansion keeps challenge coins independent of outer coins. -/
theorem singleKECoordinateLaw_expect (E : Experiment length Coin Cipher)
    (c₀ c₁ : Payload length) (j : Fin J) (b : Bool) (test : Bool → ℝ) :
    (E.singleKECoordinateLaw c₀ c₁ j b).expect test =
      E.keCoins.expect (fun r => (E.keCoins.iid length).expect (fun coins =>
        (E.decode (E.oracleCiphertext c₀ c₁ j (E.encrypt b r) coins)).expect
          (fun decoded => fairBit.expect (fun fair =>
            test (orient (slotBit c₀ j) (slotBit c₁ j) decoded fair))))) := by
  simp only [singleKECoordinateLaw, expect_map, expect_joint, challengeLaw, oracleLaw]

/-- Equality for arbitrary real tests proves the single-challenge composition
 has the same law as the easier shared-table representation, including dummy
 positions. No distributional equivalence is left as a premise. -/
theorem singleKECoordinateLaw_expect_eq (E : Experiment length Coin Cipher)
    (c₀ c₁ : Payload length) (j : Fin J) (b : Bool) (test : Bool → ℝ) :
    (E.singleKECoordinateLaw c₀ c₁ j b).expect test =
      (E.coordinateLaw c₀ c₁ j b).expect test := by
  rw [singleKECoordinateLaw_expect, coordinateLaw_expect]
  by_cases hj : j.val < length
  · simp only [oracleCiphertext_resample E c₀ c₁ j hj]
    let f : (Fin length → Coin) → ℝ := fun coins =>
      (E.decode (E.encryptVector (insertedPayload c₀ c₁ j b) coins)).expect
        (fun decoded => fairBit.expect (fun fair =>
          test (orient (slotBit c₀ j) (slotBit c₁ j) decoded fair)))
    exact independent_resample_coordinate (I := Fin length) E.keCoins ⟨j.val, hj⟩ f
  · simp only [slotBit, dite_eq_right hj, orient, ↓reduceIte, expect_const]

/-- The separately sampled single KE baseline has the same acceptance as the
 table experiment whose telescoping identity was proved above. -/
theorem singleKEBaselineLaw_acceptance (E : Experiment length Coin Cipher)
    (J : Nat) [NeZero J] (b : Bool) :
    (E.singleKEBaselineLaw J b).testAcceptance id =
      (E.baselineLaw J b).testAcceptance id := by
  unfold singleKEBaselineLaw baselineLaw testAcceptance prob
  simp only [expect_map, expect_joint]
  apply FiniteRealLaw.expect_congr
  intro cs
  apply FiniteRealLaw.expect_congr
  intro j
  exact singleKECoordinateLaw_expect_eq E cs.1 cs.2 j b _

/-- P6 for the external-ciphertext oracle and independently sampled KE challenge.
 The right-hand advantage still uses the original complete honest Enc laws. -/
theorem singleKE_baseline_gap (E : Experiment length Coin Cipher)
    (J : Nat) [NeZero J] (h : length ≤ J) :
    (E.singleKEBaselineLaw J true).testAcceptance id -
      (E.singleKEBaselineLaw J false).testAcceptance id =
      2 * signedAdvantage (E.honestLaw false) (E.honestLaw true) id / J := by
  rw [singleKEBaselineLaw_acceptance, singleKEBaselineLaw_acceptance,
    baseline_gap_eq_twice_advantage E J h]

/-- A complete finite law is determined by all its real-test expectations. -/
theorem law_eq_of_expect_eq {A : Type*} [Fintype A]
    (μ ν : FiniteRealLaw A) (h : ∀ test : A → ℝ, μ.expect test = ν.expect test) : μ = ν := by
  classical
  have hw : μ.weight = ν.weight := by
    funext a
    have ha := h (fun x => if x = a then 1 else 0)
    simpa [expect] using ha
  cases μ
  cases ν
  simp_all

/-- Not merely an acceptance comparison: the two finite Boolean laws are equal. -/
theorem singleKECoordinateLaw_eq (E : Experiment length Coin Cipher)
    (c₀ c₁ : Payload length) (j : Fin J) (b : Bool) :
    E.singleKECoordinateLaw c₀ c₁ j b = E.coordinateLaw c₀ c₁ j b := by
  exact law_eq_of_expect_eq _ _ (singleKECoordinateLaw_expect_eq E c₀ c₁ j b)

/-- The two full baseline laws agree, not just one chosen test's acceptance. -/
theorem singleKEBaselineLaw_eq (E : Experiment length Coin Cipher)
    (J : Nat) [NeZero J] (b : Bool) :
    E.singleKEBaselineLaw J b = E.baselineLaw J b := by
  unfold singleKEBaselineLaw baselineLaw
  simp_rw [singleKECoordinateLaw_eq]

/-- At a padded dummy coordinate the entire output law is the independent fair
 bit. The original ciphertext still has exactly `length` coordinates. -/
theorem singleKECoordinateLaw_dummy (E : Experiment length Coin Cipher)
    (c₀ c₁ : Payload length) (j : Fin J) (hj : length ≤ j.val) (b : Bool) :
    E.singleKECoordinateLaw c₀ c₁ j b = fairBit := by
  apply law_eq_of_expect_eq
  intro test
  rw [singleKECoordinateLaw_expect_eq, coordinateLaw_expect]
  simp only [slotBit, dite_eq_right (not_lt.mpr hj), orient, ↓reduceIte, expect_const]

/-- Equal endpoint bits also return the entire fair law, even if the supplied
 challenge or intermediate vector is malformed for the inner M/ECC scheme. -/
theorem singleKECoordinateLaw_equal_bits (E : Experiment length Coin Cipher)
    (c₀ c₁ : Payload length) (j : Fin J) (heq : slotBit c₀ j = slotBit c₁ j)
    (b : Bool) : E.singleKECoordinateLaw c₀ c₁ j b = fairBit := by
  apply law_eq_of_expect_eq
  intro test
  rw [singleKECoordinateLaw_expect_eq, coordinateLaw_expect]
  simp only [orient, ite_eq_left heq, expect_const]

/-- The actual original random-message experiment from Section 8.1. The random
 bit, noisy honest encryption and fresh decoder outcome all remain in the law. -/
noncomputable def honestMessageLaw (E : Experiment length Coin Cipher) :
    FiniteRealLaw (Bool × Bool) := fairBit.joint E.honestLaw

noncomputable def honestAccuracy (E : Experiment length Coin Cipher) : ℝ :=
  E.honestMessageLaw.prob (fun out => out.2 = out.1)

theorem probability_false (μ : FiniteRealLaw Bool) :
    μ.prob (fun b => b = false) = 1 - μ.testAcceptance id := by
  have heq : (fun b : Bool => b = false) = (fun b => ¬ id b = true) := by
    funext b
    cases b <;> simp
  rw [heq, prob_compl]
  rfl

/-- Signed advantage is exactly honest random-message accuracy minus one half;
 this identity does not invoke any inner decryption-correctness event. -/
theorem honestAccuracy_eq (E : Experiment length Coin Cipher) :
    E.honestAccuracy = 1 / 2 +
      signedAdvantage (E.honestLaw false) (E.honestLaw true) id := by
  unfold honestAccuracy honestMessageLaw
  rw [prob_joint]
  simp only [fairBit, expect, uniform, Fintype.sum_bool, Fintype.card_bool]
  rw [probability_false]
  change (2 : ℝ)⁻¹ * (E.honestLaw true).testAcceptance id +
    (2 : ℝ)⁻¹ * (1 - (E.honestLaw false).testAcceptance id) = _
  unfold signedAdvantage
  ring

/-- The exact Section 8 equation expressed directly in honest accuracy. -/
theorem singleKE_gap_eq_accuracy (E : Experiment length Coin Cipher)
    (J : Nat) [NeZero J] (h : length ≤ J) :
    (E.singleKEBaselineLaw J true).testAcceptance id -
      (E.singleKEBaselineLaw J false).testAcceptance id =
      2 * (E.honestAccuracy - 1 / 2) / J := by
  rw [singleKE_baseline_gap E J h, honestAccuracy_eq]
  ring

/-- Fixed-key threshold transfer for the actual independently sampled challenge
 law, ready to instantiate the count extractor's two baseline laws. -/
theorem singleKE_baseline_gap_lower_bound (E : Experiment length Coin Cipher)
    (J : Nat) [NeZero J] (h : length ≤ J) (a₀ : ℝ)
    (ha : a₀ ≤ signedAdvantage (E.honestLaw false) (E.honestLaw true) id) :
    2 * a₀ / J ≤ (E.singleKEBaselineLaw J true).testAcceptance id -
      (E.singleKEBaselineLaw J false).testAcceptance id := by
  rw [singleKE_baseline_gap E J h]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num))
    (Nat.cast_nonneg J)

/-- Direct estimator-threshold interface in terms of original honest accuracy. -/
theorem singleKE_gap_of_accuracy_threshold (E : Experiment length Coin Cipher)
    (J : Nat) [NeZero J] (h : length ≤ J) (zeta : ℝ)
    (ha : 1 / 2 + zeta * J / 2 ≤ E.honestAccuracy) :
    zeta ≤ (E.singleKEBaselineLaw J true).testAcceptance id -
      (E.singleKEBaselineLaw J false).testAcceptance id := by
  rw [singleKE_gap_eq_accuracy E J h]
  have hJ : (0 : ℝ) < J := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne J)
  apply (le_div_iff₀ hJ).mpr
  linarith

/-- Threshold transfer used by the fixed-key count extractor. -/
theorem baseline_gap_lower_bound (E : Experiment length Coin Cipher)
    (J : Nat) [NeZero J] (h : length ≤ J) (a₀ : ℝ)
    (ha : a₀ ≤ signedAdvantage (E.honestLaw false) (E.honestLaw true) id) :
    2 * a₀ / J ≤ (E.baselineLaw J true).testAcceptance id -
      (E.baselineLaw J false).testAcceptance id := by
  rw [baseline_gap_eq_twice_advantage E J h]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num))
    (Nat.cast_nonneg J)

end Experiment
end OrientedSampler
end NuSeal
