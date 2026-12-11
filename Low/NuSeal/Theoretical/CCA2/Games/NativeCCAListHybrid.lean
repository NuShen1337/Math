import Theoretical.CCA2.Games.NativeCCAListCPA

/-! List membership followed by the existing, exactly oriented bit hybrid.
The collector may depend on the public key and word ciphertext, but not on
the reduction's private pair of seeds. No query-index guess is made. The
native circuit realization and the complete CCA coupling remain separate.
-/
namespace NuSeal.NativeCCA.ListHybrid
open FiniteRealLaw OrientedSampler
open OrientedSampler.Experiment

variable {PK Coin Core : Type*} [Fintype PK] [Fintype Coin] [Fintype Core]
  {ell q : Nat}

noncomputable def wordEnc (coins : FiniteRealLaw Coin)
    (enc : PK → Bool → Coin → Core) (pk : PK) (seed : Word ell) :
    FiniteRealLaw (Fin ell → Core) :=
  (coins.iid ell).map (fun tape i => enc pk (seed i) (tape i))

noncomputable def pairExperiment (coins : FiniteRealLaw Coin)
    (enc : PK → Bool → Coin → Core)
    (collect : PK → (Fin ell → Core) → FiniteRealLaw (ListCPA.Queries (Word ell) q))
    (pk : PK) (s0 s1 : Word ell) : Experiment ell Coin Core := by
  classical
  exact {
    payload := fun b => pure (if b then s1 else s0)
    keCoins := coins
    encrypt := enc pk
    decode := fun c => (collect pk c).map fun queries => decide (ListCPA.Contains queries s0) }

omit [Fintype PK] in
theorem pair_honest_acceptance (coins : FiniteRealLaw Coin)
    (enc : PK → Bool → Coin → Core)
    (collect : PK → (Fin ell → Core) → FiniteRealLaw (ListCPA.Queries (Word ell) q))
    (pk : PK) (s0 s1 : Word ell) (b : Bool) :
    ((pairExperiment coins enc collect pk s0 s1).honestLaw b).testAcceptance id =
      (wordEnc coins enc pk (if b then s1 else s0)).expect
        (fun c => (collect pk c).prob (fun queries => ListCPA.Contains queries s0)) := by
  classical
  rw [honestLaw_acceptance]
  simp only [pairExperiment, expect_pure, decodedLaw, testAcceptance, prob,
    expect_map, expect_joint, id_eq]
  change (wordEnc coins enc pk (if b then s1 else s0)).expect _ = _
  apply expect_congr
  intro c
  apply expect_congr
  intro queries
  simp [indicator]

/-- This experiment uses the previously proved external-ciphertext oracle:
its selected challenge is freshly and independently encrypted as a single bit.
Reversed endpoint bits complement the output; equal bits return a fair bit. -/
noncomputable def bitLaw [NeZero ell] (keys : FiniteRealLaw PK)
    (coins : FiniteRealLaw Coin) (enc : PK → Bool → Coin → Core)
    (collect : PK → (Fin ell → Core) → FiniteRealLaw (ListCPA.Queries (Word ell) q))
    (b : Bool) : FiniteRealLaw Bool :=
  keys.bind fun pk => (uniform (Word ell)).bind fun s0 =>
    (uniform (Word ell)).bind fun s1 =>
      (pairExperiment coins enc collect pk s0 s1).singleKEBaselineLaw ell b

omit [Fintype PK] in
theorem pair_external_law [NeZero ell] (coins : FiniteRealLaw Coin)
    (enc : PK → Bool → Coin → Core)
    (collect : PK → (Fin ell → Core) → FiniteRealLaw (ListCPA.Queries (Word ell) q))
    (pk : PK) (s0 s1 : Word ell) (b : Bool) :
    (pairExperiment coins enc collect pk s0 s1).singleKEBaselineLaw ell b =
      (coins.map (enc pk b)).bind (fun c => (uniform (Fin ell)).bind fun j =>
        (pairExperiment coins enc collect pk s0 s1).oracleLaw s0 s1 j c) := by
  apply eq_of_expect_eq
  intro test
  simp only [singleKEBaselineLaw, payloadPairs, singleKECoordinateLaw, challengeLaw,
    expect_map, expect_joint, expect_bind]
  change (pure s0).expect (fun a => (pure s1).expect (fun d =>
    (uniform (Fin ell)).expect (fun j => coins.expect (fun r =>
      ((pairExperiment coins enc collect pk s0 s1).oracleLaw a d j (enc pk b r)).expect test)))) = _
  simp only [expect_pure]
  exact FiniteRealLaw.expect_comm _ _ _

/-- The actual response kernel has only the public key and one ciphertext as
external inputs. In particular it receives neither the challenge bit nor the
challenge coin. Its own pair, slot, vector coins and fair bit are independent. -/
noncomputable def response [NeZero ell] (coins : FiniteRealLaw Coin)
    (enc : PK → Bool → Coin → Core)
    (collect : PK → (Fin ell → Core) → FiniteRealLaw (ListCPA.Queries (Word ell) q))
    (pk : PK) (challenge : Core) : FiniteRealLaw Bool :=
  (uniform (Word ell)).bind fun s0 => (uniform (Word ell)).bind fun s1 =>
    (uniform (Fin ell)).bind fun j =>
      (pairExperiment coins enc collect pk s0 s1).oracleLaw s0 s1 j challenge

theorem bitLaw_external [NeZero ell] (keys : FiniteRealLaw PK)
    (coins : FiniteRealLaw Coin) (enc : PK → Bool → Coin → Core)
    (collect : PK → (Fin ell → Core) → FiniteRealLaw (ListCPA.Queries (Word ell) q))
    (b : Bool) :
    bitLaw keys coins enc collect b = keys.bind (fun pk =>
      (coins.map (enc pk b)).bind (response coins enc collect pk)) := by
  unfold bitLaw
  simp_rw [pair_external_law]
  congr 1
  funext pk
  calc
    _ = (uniform (Word ell)).bind (fun s0 => (coins.map (enc pk b)).bind fun c =>
        (uniform (Word ell)).bind fun s1 => (uniform (Fin ell)).bind fun j =>
          (pairExperiment coins enc collect pk s0 s1).oracleLaw s0 s1 j c) := by
            congr 1
            funext s0
            exact bind_comm _ _ _
    _ = _ := bind_comm _ _ _

theorem bit_acceptance [NeZero ell] (keys : FiniteRealLaw PK)
    (coins : FiniteRealLaw Coin) (enc : PK → Bool → Coin → Core)
    (collect : PK → (Fin ell → Core) → FiniteRealLaw (ListCPA.Queries (Word ell) q))
    (b : Bool) :
    (bitLaw keys coins enc collect b).testAcceptance id =
      keys.expect (fun pk => (uniform (Word ell)).expect fun s0 =>
        (uniform (Word ell)).expect fun s1 =>
          ((pairExperiment coins enc collect pk s0 s1).singleKEBaselineLaw ell b).testAcceptance id) := by
  simp only [bitLaw, testAcceptance, prob, expect_bind]

/-- Exact signed gap of the constructed single-bit experiment. The length
loss follows from the existing hybrid telescope; there is no Q factor. -/
theorem bit_gap [NeZero ell] (keys : FiniteRealLaw PK)
    (coins : FiniteRealLaw Coin) (enc : PK → Bool → Coin → Core)
    (collect : PK → (Fin ell → Core) → FiniteRealLaw (ListCPA.Queries (Word ell) q)) :
    (bitLaw keys coins enc collect true).testAcceptance id -
      (bitLaw keys coins enc collect false).testAcceptance id =
      ((ListCPA.experiment keys (wordEnc coins enc) collect true).prob (fun b => b = true) -
        (ListCPA.experiment keys (wordEnc coins enc) collect false).prob (fun b => b = true)) /
        ell := by
  rw [bit_acceptance, bit_acceptance, ← expect_sub]
  simp only [← expect_sub]
  have hp : ∀ pk s0 s1,
      ((pairExperiment coins enc collect pk s0 s1).singleKEBaselineLaw ell true).testAcceptance id -
      ((pairExperiment coins enc collect pk s0 s1).singleKEBaselineLaw ell false).testAcceptance id =
      (((pairExperiment coins enc collect pk s0 s1).honestLaw true).testAcceptance id -
        ((pairExperiment coins enc collect pk s0 s1).honestLaw false).testAcceptance id) /
        ell := by
    intro pk s0 s1
    rw [singleKEBaselineLaw_acceptance, singleKEBaselineLaw_acceptance]
    exact baseline_gap _ ell le_rfl
  simp_rw [hp, pair_honest_acceptance]
  rw [ListCPA.branch_probability, ListCPA.branch_probability]
  simp only [↓reduceIte, div_eq_mul_inv, expect_mul_const, expect_sub]

/-- Query-list hit bound for the concrete independent bit encryption laws.
The computational multiplier is 2*ell, including native half-gap normalization;
the query count occurs only in the independent-seed guessing term. -/
theorem hit_le_single_bit [NeZero ell] (keys : FiniteRealLaw PK)
    (coins : FiniteRealLaw Coin) (enc : PK → Bool → Coin → Core)
    (collect : PK → (Fin ell → Core) → FiniteRealLaw (ListCPA.Queries (Word ell) q)) :
    ListCPA.hitProbability keys (wordEnc coins enc) collect ≤
      2 * ell * |signedAdvantage (bitLaw keys coins enc collect false)
        (bitLaw keys coins enc collect true) id| + (q : ℝ) / (2 : ℝ)^ell := by
  have h := ListCPA.hit_le_cpa keys (wordEnc coins enc) collect
  have hg := bit_gap keys coins enc collect
  have hn : (ell : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne ell
  have he := (eq_div_iff hn).mp hg
  rw [← he] at h
  simp only [signedAdvantage]
  have hcard : (Fintype.card (Word ell) : ℝ) = (2 : ℝ)^ell := by
    simp [Word]
  rw [hcard] at h
  have habs : |(((bitLaw keys coins enc collect true).testAcceptance id -
      (bitLaw keys coins enc collect false).testAcceptance id) * ell) / 2| =
      ell * |((bitLaw keys coins enc collect true).testAcceptance id -
        (bitLaw keys coins enc collect false).testAcceptance id) / 2| := by
    rw [mul_div_right_comm, abs_mul,
      show |(ell : ℝ)| = ell from abs_of_nonneg (Nat.cast_nonneg ell), mul_comm]
  rw [habs] at h
  simpa only [mul_assoc] using h

/-- A fixed coordinate avoids exact sampling from a non-power-of-two menu.
The selected coordinate is nonuniform advice, independent of each execution. -/
noncomputable def fixedBitLaw (keys : FiniteRealLaw PK)
    (coins : FiniteRealLaw Coin) (enc : PK → Bool → Coin → Core)
    (collect : PK → (Fin ell → Core) → FiniteRealLaw (ListCPA.Queries (Word ell) q))
    (j : Fin ell) (b : Bool) : FiniteRealLaw Bool :=
  keys.bind fun pk => (uniform (Word ell)).bind fun s0 =>
    (uniform (Word ell)).bind fun s1 =>
      (pairExperiment coins enc collect pk s0 s1).singleKECoordinateLaw s0 s1 j b

noncomputable def fixedResponse (coins : FiniteRealLaw Coin)
    (enc : PK → Bool → Coin → Core)
    (collect : PK → (Fin ell → Core) → FiniteRealLaw (ListCPA.Queries (Word ell) q))
    (j : Fin ell) (pk : PK) (challenge : Core) : FiniteRealLaw Bool :=
  (uniform (Word ell)).bind fun s0 => (uniform (Word ell)).bind fun s1 =>
    (pairExperiment coins enc collect pk s0 s1).oracleLaw s0 s1 j challenge

theorem fixedBitLaw_external (keys : FiniteRealLaw PK)
    (coins : FiniteRealLaw Coin) (enc : PK → Bool → Coin → Core)
    (collect : PK → (Fin ell → Core) → FiniteRealLaw (ListCPA.Queries (Word ell) q))
    (j : Fin ell) (b : Bool) :
    fixedBitLaw keys coins enc collect j b = keys.bind (fun pk =>
      (coins.map (enc pk b)).bind (fixedResponse coins enc collect j pk)) := by
  apply eq_of_expect_eq
  intro test
  simp only [fixedBitLaw, fixedResponse, expect_bind, singleKECoordinateLaw,
    expect_map, expect_joint, challengeLaw]
  change keys.expect (fun pk => (uniform (Word ell)).expect fun s0 =>
    (uniform (Word ell)).expect fun s1 => coins.expect fun r =>
      ((pairExperiment coins enc collect pk s0 s1).oracleLaw s0 s1 j (enc pk b r)).expect test) = _
  simp_rw [FiniteRealLaw.expect_comm (uniform (Word ell)) coins]

set_option maxHeartbeats 800000 in
theorem bitLaw_average [NeZero ell] (keys : FiniteRealLaw PK)
    (coins : FiniteRealLaw Coin) (enc : PK → Bool → Coin → Core)
    (collect : PK → (Fin ell → Core) → FiniteRealLaw (ListCPA.Queries (Word ell) q))
    (b : Bool) :
    (bitLaw keys coins enc collect b).testAcceptance id =
      (uniform (Fin ell)).expect (fun j =>
        (fixedBitLaw keys coins enc collect j b).testAcceptance id) := by
  rw [bit_acceptance]
  simp only [singleKEBaselineLaw, testAcceptance, prob, expect_map, expect_joint,
    payloadPairs]
  change keys.expect (fun pk => (uniform (Word ell)).expect fun s0 =>
    (uniform (Word ell)).expect fun s1 => (pure s0).expect fun a =>
      (pure s1).expect fun d => (uniform (Fin ell)).expect fun j =>
        ((pairExperiment coins enc collect pk s0 s1).singleKECoordinateLaw a d j b).expect
          (indicator (fun out => id out = true))) = _
  simp only [expect_pure]
  simp_rw [FiniteRealLaw.expect_comm (uniform (Word ell)) (uniform (Fin ell))]
  rw [FiniteRealLaw.expect_comm keys (uniform (Fin ell))]
  simp only [fixedBitLaw, expect_bind]

theorem exists_fixed_coordinate [NeZero ell] (keys : FiniteRealLaw PK)
    (coins : FiniteRealLaw Coin) (enc : PK → Bool → Coin → Core)
    (collect : PK → (Fin ell → Core) → FiniteRealLaw (ListCPA.Queries (Word ell) q)) :
    ∃ j : Fin ell, ListCPA.hitProbability keys (wordEnc coins enc) collect ≤
      2 * ell * |signedAdvantage (fixedBitLaw keys coins enc collect j false)
        (fixedBitLaw keys coins enc collect j true) id| + (q : ℝ) / (2 : ℝ)^ell := by
  classical
  let a : Fin ell → ℝ := fun j => signedAdvantage
    (fixedBitLaw keys coins enc collect j false) (fixedBitLaw keys coins enc collect j true) id
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun j => |a j|)
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin ell)).Nonempty)
  have hm := (uniform (Fin ell)).expect_abs_sub_le_const a (fun _ => 0) |a j|
    (fun i => by simpa using hj i (Finset.mem_univ i))
  simp only [expect_const, sub_zero] at hm
  have ha : signedAdvantage (bitLaw keys coins enc collect false)
      (bitLaw keys coins enc collect true) id = (uniform (Fin ell)).expect a := by
    simp only [signedAdvantage, bitLaw_average, a, div_eq_mul_inv,
      expect_mul_const, expect_sub]
  have hh := hit_le_single_bit keys coins enc collect
  rw [ha] at hh
  refine ⟨j, hh.trans ?_⟩
  have hs : 2 * (ell : ℝ) * |(uniform (Fin ell)).expect a| ≤ 2 * ell * |a j| :=
    mul_le_mul_of_nonneg_left hm (by positivity)
  exact add_le_add hs le_rfl

end NuSeal.NativeCCA.ListHybrid
