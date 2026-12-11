import Theoretical.Probability.FiniteConcentration
import Theoretical.Transfer.EstimatorBudget
import Theoretical.Recovery.FixedKeyExtraction
import Theoretical.Probability.Isolation

namespace NuSeal
open scoped BigOperators
open FiniteRealLaw

namespace FiniteRealLaw

theorem prob_singleton {Ω : Type*} [Fintype Ω] (μ : FiniteRealLaw Ω) (a : Ω) :
    μ.prob (fun ω => ω = a) = μ.weight a := by
  classical
  simp [prob, expect, indicator]

theorem independent_coordinate_expect {I Ω : Type*} [Fintype I] [DecidableEq I]
    [Fintype Ω] (K : I → FiniteRealLaw Ω) (j : I) (f : Ω → ℝ) :
    (independent K).expect (fun xs => f (xs j)) = (K j).expect f := by
  classical
  have hf : (fun xs : I → Ω => f (xs j)) =
      (fun xs => ∏ i, if i = j then f (xs i) else 1) := by
    funext xs
    simp
  rw [hf, expect_independent_prod K (fun i x => if i = j then f x else 1)]
  have hterm : ∀ i, (K i).expect (fun x => if i = j then f x else 1) =
      if i = j then (K j).expect f else 1 := by
    intro i
    by_cases hi : i = j
    · subst i; simp
    · simp [hi]
  simp_rw [hterm]
  simp

/-- Every coordinate marginal of the constructed product law is its declared
law. This is a derived identity, not an extra sampling assumption. -/
theorem independent_coordinate_map {I Ω : Type*} [Fintype I] [DecidableEq I]
    [Fintype Ω] (K : I → FiniteRealLaw Ω) (j : I) :
    (independent K).map (fun xs => xs j) = K j := by
  apply ext_weights
  funext a
  rw [← prob_singleton, prob_map]
  change (independent K).expect (fun xs => indicator (fun ω => ω = a) (xs j)) = _
  rw [independent_coordinate_expect]
  exact prob_singleton _ _

end FiniteRealLaw

/-- Exact count of accepting Boolean samples. -/
def acceptanceCount {n : Nat} (xs : Fin n → Bool) : Int :=
  ∑ i, if xs i then 1 else 0

theorem sampleMean_eq_count {n : Nat} (xs : Fin n → Bool) :
    sampleMean id xs = (acceptanceCount xs : ℝ) / n := by
  unfold sampleMean acceptanceCount bernoulliValue indicator
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  cases h : xs i <;> simp []

def baselineZero (length : Nat) : Fin (length + 2) := ⟨0, by omega⟩
def baselineOne (length : Nat) : Fin (length + 2) := ⟨1, by omega⟩
def witnessProbe {length : Nat} (j : Fin length) : Fin (length + 2) :=
  ⟨j.val + 2, by omega⟩

/-- For a fixed complete context, every coordinate is one fresh Bernoulli
experiment; different batches and every sample are product-distributed. -/
noncomputable def fixedKeySamples {length : Nat}
    (K : Fin (length + 2) → FiniteRealLaw Bool) (n : Nat) :
    FiniteRealLaw (Fin (length + 2) → Fin n → Bool) :=
  independent (fun j => (K j).iid n)

/-- The implemented count-based output of the fixed-key extractor. -/
def countExtractor {length n : Nat}
    (samples : Fin (length + 2) → Fin n → Bool) : Fin length → Bool := fun j =>
  nearestBaselineCounts (acceptanceCount (samples (baselineZero length)))
    (acceptanceCount (samples (baselineOne length)))
    (acceptanceCount (samples (witnessProbe j)))

/-- The fixed-key extraction probability with the concentration premise fully
discharged for the constructed fresh-sample law and the exact rational budget.
Only the common-selector endpoint conditions remain; no extractor-success or
concentration assertion is assumed. -/
theorem fixed_key_count_success
    {length : Nat} (K : Fin (length + 2) → FiniteRealLaw Bool)
    (verify : (Fin length → Bool) → Bool) (selector : Fin length → Bool)
    (zeta : ℚ) (beta : ℝ) (kappa : Nat) (hz : 0 < zeta) (hk : 0 < kappa)
    (hgap : (zeta : ℝ) ≤ (K (baselineOne length)).testAcceptance id -
      (K (baselineZero length)).testAcceptance id)
    (hbeta : beta ≤ (zeta : ℝ) / 16)
    (hinvalid : verify selector ≠ true →
      |(K (baselineOne length)).testAcceptance id -
        (K (baselineZero length)).testAcceptance id| ≤ 2 * beta)
    (hclose : ∀ j, verify selector = true →
      |(K (witnessProbe j)).testAcceptance id -
        (if selector j then (K (baselineOne length)).testAcceptance id
          else (K (baselineZero length)).testAcceptance id)| ≤ 2 * beta) :
    let n := extractorSampleCount zeta kappa (probeBudgetBits (length + 2))
    1 - (1 / 2 : ℝ) ^ kappa ≤
      (fixedKeySamples K n).prob (fun samples => verify (countExtractor samples) = true) := by
  let n := extractorSampleCount zeta kappa (probeBudgetBits (length + 2))
  let μ := fixedKeySamples K n
  let bad : Fin (length + 2) → (Fin (length + 2) → Fin n → Bool) → Prop := fun j samples =>
    (zeta : ℝ) / 8 < |sampleMean id (samples j) - (K j).testAcceptance id|
  let good : (Fin (length + 2) → Fin n → Bool) → Prop := fun samples => ∀ j, ¬ bad j samples
  have hz' : (0 : ℝ) < zeta := by exact_mod_cast hz
  have hn : 0 < n := extractorSampleCount_pos zeta kappa _ hz (by omega)
  have htails : ∀ j, μ.prob (bad j) ≤ 2 * Real.exp (-2 * (n : ℝ) * ((zeta : ℝ) / 8) ^ 2) := by
    intro j
    have hm : μ.map (fun samples => samples j) = (K j).iid n :=
      independent_coordinate_map _ j
    rw [show μ.prob (bad j) =
      (μ.map (fun samples => samples j)).prob (fun xs =>
        (zeta : ℝ) / 8 < |sampleMean id xs - (K j).testAcceptance id|) by
          rw [prob_map], hm]
    exact (K j).iid_bernoulli_hoeffding id n hn _ (by positivity)
  have hbad := simultaneous_estimation_budget μ (length + 2) kappa (by omega)
    zeta hz bad htails
  have hfail : μ.prob (fun samples => ¬ good samples) ≤ (1 / 2 : ℝ) ^ kappa := by
    have heq : (fun samples => ¬ good samples) = (fun samples => ∃ j, bad j samples) := by
      funext samples
      simp [good]
    rw [heq]
    exact hbad
  have hmono : μ.prob good ≤ μ.prob (fun samples => verify (countExtractor samples) = true) := by
    apply μ.prob_mono
    intro samples hs
    have hest : ∀ j, |(acceptanceCount (samples j) : ℝ) / n -
        (K j).testAcceptance id| ≤ (zeta : ℝ) / 8 := by
      intro j
      have h := le_of_not_gt (hs j)
      simpa only [bad, sampleMean_eq_count] using h
    exact (fixed_key_count_extraction verify selector
      ((K (baselineZero length)).testAcceptance id)
      ((K (baselineOne length)).testAcceptance id) zeta beta ((zeta : ℝ) / 8) n
      (acceptanceCount (samples (baselineZero length)))
      (acceptanceCount (samples (baselineOne length)))
      (fun j => (K (witnessProbe j)).testAcceptance id)
      (fun j => acceptanceCount (samples (witnessProbe j)))
      (by exact_mod_cast hn) hz' hgap hbeta (le_refl _) hinvalid hclose
      (hest _) (hest _) (fun j => hest _)).2
  rw [μ.prob_compl] at hfail
  change 1 - (1 / 2 : ℝ) ^ kappa ≤ μ.prob _
  linarith

/-- Average the proved fixed-context extractor over the actual dependent
key/description law. H is sampled once, and all conditional decoder experiments
are fresh. Goodness and extraction success are not assumed independent. -/
theorem fresh_count_extraction_success
    {Pub Desc : Type*} [Fintype Pub] [Fintype Desc] {length : Nat}
    (keyLaw : FiniteRealLaw Pub) (H : Pub → FiniteRealLaw Desc)
    (K : Pub × Desc → Fin (length + 2) → FiniteRealLaw Bool)
    (verify : Pub × Desc → (Fin length → Bool) → Bool)
    (selector : Pub × Desc → Fin length → Bool) (good : Pub × Desc → Prop)
    (zeta : ℚ) (beta : ℝ) (kappa : Nat) (hz : 0 < zeta) (hk : 0 < kappa)
    (hgap : ∀ c, good c → (zeta : ℝ) ≤
      (K c (baselineOne length)).testAcceptance id -
        (K c (baselineZero length)).testAcceptance id)
    (hbeta : beta ≤ (zeta : ℝ) / 16)
    (hinvalid : ∀ c, good c → verify c (selector c) ≠ true →
      |(K c (baselineOne length)).testAcceptance id -
        (K c (baselineZero length)).testAcceptance id| ≤ 2 * beta)
    (hclose : ∀ c, good c → ∀ j, verify c (selector c) = true →
      |(K c (witnessProbe j)).testAcceptance id -
        (if selector c j then (K c (baselineOne length)).testAcceptance id
          else (K c (baselineZero length)).testAcceptance id)| ≤ 2 * beta) :
    let n := extractorSampleCount zeta kappa (probeBudgetBits (length + 2))
    (freshContext keyLaw H).prob good * (1 - (1 / 2 : ℝ) ^ kappa) ≤
      ((freshContext keyLaw H).joint (fun c => fixedKeySamples (K c) n)).prob
        (fun outcome => verify outcome.1 (countExtractor outcome.2) = true) := by
  apply fresh_good_success keyLaw H _ good _ ((1 / 2 : ℝ) ^ kappa)
  intro c hc
  exact fixed_key_count_success (K c) (verify c) (selector c) zeta beta kappa hz hk
    (hgap c hc) hbeta (hinvalid c hc) (hclose c hc)

end NuSeal
