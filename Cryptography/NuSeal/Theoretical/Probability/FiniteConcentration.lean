import Theoretical.Probability.FiniteProbability
import Theoretical.Probability.BernoulliMGF
import MathlibImports

open scoped BigOperators

namespace NuSeal
namespace FiniteRealLaw

variable {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]

/-- Finite Markov inequality, proved directly from the law's nonnegative weights. -/
theorem markov_le (μ : FiniteRealLaw Ω) (f : Ω → ℝ) (c : ℝ)
    (hf : ∀ ω, 0 ≤ f ω) (hc : 0 < c) :
    μ.prob (fun ω => c ≤ f ω) ≤ μ.expect f / c := by
  apply (le_div_iff₀ hc).mpr
  have hp : ∀ ω, indicator (fun ω => c ≤ f ω) ω * c ≤ f ω := by
    intro ω
    by_cases h : c ≤ f ω
    · simp [h]
    · simp [h, hf ω]
  simpa only [expect_mul_const, prob] using μ.expect_mono hp

/-- Chernoff's upper-tail inequality for any finite real-valued law. -/
theorem chernoff_upper_le (μ : FiniteRealLaw Ω) (f : Ω → ℝ) (r t : ℝ)
    (ht : 0 < t) :
    μ.prob (fun ω => r ≤ f ω) ≤
      Real.exp (-t * r) * μ.expect (fun ω => Real.exp (t * f ω)) := by
  calc
    μ.prob (fun ω => r ≤ f ω) ≤
        μ.prob (fun ω => Real.exp (t * r) ≤ Real.exp (t * f ω)) :=
      μ.prob_mono (fun ω h => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht.le))
    _ ≤ μ.expect (fun ω => Real.exp (t * f ω)) / Real.exp (t * r) :=
      μ.markov_le _ _ (fun ω => (Real.exp_pos _).le) (Real.exp_pos _)
    _ = Real.exp (-t * r) * μ.expect (fun ω => Real.exp (t * f ω)) := by
      rw [div_eq_mul_inv, ← Real.exp_neg]
      rw [neg_mul]
      exact mul_comm _ _

/-- A two-event union bound. It imposes no independence condition. -/
theorem prob_or_le (μ : FiniteRealLaw Ω) (G H : Ω → Prop) :
    μ.prob (fun ω => G ω ∨ H ω) ≤ μ.prob G + μ.prob H := by
  have hp : ∀ ω, indicator (fun ω => G ω ∨ H ω) ω ≤
      indicator G ω + indicator H ω := by
    intro ω
    by_cases hg : G ω <;> by_cases hh : H ω <;> simp [indicator, hg, hh]
  simpa only [expect_add, prob] using μ.expect_mono hp

/-- Bernoulli output embedded in the reals as its exact zero/one indicator. -/
noncomputable def bernoulliValue (X : Ω → Bool) (ω : Ω) : ℝ :=
  indicator (fun ω => X ω = true) ω

/-- The exact finite moment-generating formula; no rationality of the weights is used. -/
theorem expect_bernoulli_exp (μ : FiniteRealLaw Ω) (X : Ω → Bool) (t : ℝ) :
    μ.expect (fun ω => Real.exp (t * (bernoulliValue X ω - μ.testAcceptance X))) =
      (1 - μ.testAcceptance X) * Real.exp (-t * μ.testAcceptance X) +
        μ.testAcceptance X * Real.exp (t * (1 - μ.testAcceptance X)) := by
  let p := μ.testAcceptance X
  have hp : μ.expect (bernoulliValue X) = p := rfl
  calc
    μ.expect (fun ω => Real.exp (t * (bernoulliValue X ω - p))) =
        μ.expect (fun ω => Real.exp (-t * p) + bernoulliValue X ω *
          (Real.exp (t * (1 - p)) - Real.exp (-t * p))) := by
      apply μ.expect_congr
      intro ω
      by_cases h : X ω = true
      · simp [bernoulliValue, h]
      · simp [bernoulliValue, h, mul_neg]
    _ = (1 - p) * Real.exp (-t * p) + p * Real.exp (t * (1 - p)) := by
      rw [expect_add, expect_const, expect_mul_const, hp]
      ring

/-- A fixed-context empirical Bernoulli mean. Each argument is an entire fresh
sample from the given law. -/
noncomputable def sampleMean (X : Ω → Bool) {n : ℕ} (xs : Fin n → Ω) : ℝ :=
  (∑ i, bernoulliValue X (xs i)) / n

/-- Executable exact counting of true outputs. No real comparisons are used. -/
def sampleCount (X : Ω → Bool) {n : ℕ} (xs : Fin n → Ω) : ℕ :=
  ∑ i, if X (xs i) then 1 else 0

omit [Fintype Ω] in
/-- The probabilistic empirical-mean specification is exactly the executable
integer count divided by the common number of samples. -/
theorem sampleMean_eq_count (X : Ω → Bool) {n : ℕ} (xs : Fin n → Ω) :
    sampleMean X xs = (sampleCount X xs : ℝ) / n := by
  unfold sampleMean sampleCount
  congr 1
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : X (xs i) = true <;> simp [bernoulliValue, h]

/-- Exponentials of sums factor under the explicit independent product law. -/
theorem expect_iid_exp_sum (μ : FiniteRealLaw Ω) (f : Ω → ℝ) (n : ℕ) (t : ℝ) :
    (μ.iid n).expect (fun xs => Real.exp (t * ∑ i, f (xs i))) =
      (μ.expect (fun ω => Real.exp (t * f ω))) ^ n := by
  calc
    (μ.iid n).expect (fun xs => Real.exp (t * ∑ i, f (xs i))) =
        (μ.iid n).expect (fun xs => ∏ i, Real.exp (t * f (xs i))) := by
      apply (μ.iid n).expect_congr
      intro xs
      rw [Finset.mul_sum, Real.exp_sum]
    _ = (μ.expect (fun ω => Real.exp (t * f ω))) ^ n := by
      unfold iid
      simpa using expect_independent_prod (fun _ : Fin n => μ)
        (fun _ ω => Real.exp (t * f ω))

/-- Product MGF bound for an arbitrary centered scalar experiment. The MGF
premise is discharged for Bernoulli variables below. -/
theorem iid_exp_sum_le_of_mgf (μ : FiniteRealLaw Ω) (f : Ω → ℝ) (n : ℕ)
    (hmgf : ∀ t : ℝ, μ.expect (fun ω => Real.exp (t * f ω)) ≤ Real.exp (t ^ 2 / 8))
    (t : ℝ) :
    (μ.iid n).expect (fun xs => Real.exp (t * ∑ i, f (xs i))) ≤
      Real.exp (n * t ^ 2 / 8) := by
  rw [expect_iid_exp_sum]
  calc
    (μ.expect (fun ω => Real.exp (t * f ω))) ^ n ≤ (Real.exp (t ^ 2 / 8)) ^ n :=
      pow_le_pow_left₀ (μ.expect_nonneg (fun ω => (Real.exp_pos _).le)) (hmgf t) n
    _ = Real.exp (n * t ^ 2 / 8) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

/-- Optimized upper tail with the exact Bernoulli Hoeffding exponent. -/
theorem iid_sum_upper_le_of_mgf (μ : FiniteRealLaw Ω) (f : Ω → ℝ) (n : ℕ)
    (hmgf : ∀ t : ℝ, μ.expect (fun ω => Real.exp (t * f ω)) ≤ Real.exp (t ^ 2 / 8))
    (η : ℝ) (hη : 0 < η) :
    (μ.iid n).prob (fun xs => n * η ≤ ∑ i, f (xs i)) ≤
      Real.exp (-2 * n * η ^ 2) := by
  calc
    (μ.iid n).prob (fun xs => n * η ≤ ∑ i, f (xs i)) ≤
        Real.exp (-(4 * η) * (n * η)) *
          (μ.iid n).expect (fun xs => Real.exp ((4 * η) * ∑ i, f (xs i))) :=
      (μ.iid n).chernoff_upper_le _ _ _ (by linarith)
    _ ≤ Real.exp (-(4 * η) * (n * η)) * Real.exp (n * (4 * η) ^ 2 / 8) :=
      mul_le_mul_of_nonneg_left (μ.iid_exp_sum_le_of_mgf f n hmgf (4 * η))
        (Real.exp_pos _).le
    _ = Real.exp (-2 * n * η ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- Optimized lower tail, obtained with the same MGF theorem at negative arguments. -/
theorem iid_sum_lower_le_of_mgf (μ : FiniteRealLaw Ω) (f : Ω → ℝ) (n : ℕ)
    (hmgf : ∀ t : ℝ, μ.expect (fun ω => Real.exp (t * f ω)) ≤ Real.exp (t ^ 2 / 8))
    (η : ℝ) (hη : 0 < η) :
    (μ.iid n).prob (fun xs => n * η ≤ -(∑ i, f (xs i))) ≤
      Real.exp (-2 * n * η ^ 2) := by
  have hneg : ∀ t : ℝ, μ.expect (fun ω => Real.exp (t * (-f ω))) ≤
      Real.exp (t ^ 2 / 8) := by
    intro t
    simpa only [mul_neg, neg_mul, neg_sq] using hmgf (-t)
  simpa only [Finset.sum_neg_distrib] using
    μ.iid_sum_upper_le_of_mgf (fun ω => -f ω) n hneg η hη

/-- Two-sided finite-sum Hoeffding from a scalar MGF bound. -/
theorem iid_sum_abs_le_of_mgf (μ : FiniteRealLaw Ω) (f : Ω → ℝ) (n : ℕ)
    (hmgf : ∀ t : ℝ, μ.expect (fun ω => Real.exp (t * f ω)) ≤ Real.exp (t ^ 2 / 8))
    (η : ℝ) (hη : 0 < η) :
    (μ.iid n).prob (fun xs => n * η < |∑ i, f (xs i)|) ≤
      2 * Real.exp (-2 * n * η ^ 2) := by
  calc
    (μ.iid n).prob (fun xs => n * η < |∑ i, f (xs i)|) ≤
        (μ.iid n).prob (fun xs => n * η ≤ ∑ i, f (xs i) ∨
          n * η ≤ -(∑ i, f (xs i))) := by
      apply (μ.iid n).prob_mono
      intro xs h
      rcases lt_abs.mp h with h | h
      · exact Or.inl h.le
      · exact Or.inr (by linarith)
    _ ≤ (μ.iid n).prob (fun xs => n * η ≤ ∑ i, f (xs i)) +
        (μ.iid n).prob (fun xs => n * η ≤ -(∑ i, f (xs i))) :=
      (μ.iid n).prob_or_le _ _
    _ ≤ 2 * Real.exp (-2 * n * η ^ 2) := by
      have hu := μ.iid_sum_upper_le_of_mgf f n hmgf η hη
      have hl := μ.iid_sum_lower_le_of_mgf f n hmgf η hη
      linarith

omit [Fintype Ω] in
/-- Exact centering of an empirical mean when the number of samples is positive. -/
theorem centered_sum_eq (X : Ω → Bool) {n : ℕ} (hn : 0 < n)
    (xs : Fin n → Ω) (p : ℝ) :
    (∑ i, (bernoulliValue X (xs i) - p)) = n * (sampleMean X xs - p) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  simp only [sampleMean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The scalar Hoeffding lemma instantiated with the actual probability of a
Boolean output under an arbitrary finite real-weighted law. -/
theorem bernoulli_mgf_le (μ : FiniteRealLaw Ω) (X : Ω → Bool) (t : ℝ) :
    μ.expect (fun ω => Real.exp (t * (bernoulliValue X ω - μ.testAcceptance X))) ≤
      Real.exp (t ^ 2 / 8) := by
  rw [expect_bernoulli_exp]
  exact NuSeal.bernoulli_centered_mgf_le _ _
    (μ.prob_nonneg _) (μ.prob_le_one _)

/-- P7: Hoeffding's inequality for the empirical mean of fresh independent
Bernoulli experiments at a fixed context, with the original constant 2. -/
theorem iid_bernoulli_hoeffding (μ : FiniteRealLaw Ω) (X : Ω → Bool)
    (n : ℕ) (hn : 0 < n) (η : ℝ) (hη : 0 < η) :
    (μ.iid n).prob (fun xs => η < |sampleMean X xs - μ.testAcceptance X|) ≤
      2 * Real.exp (-2 * n * η ^ 2) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  calc
    (μ.iid n).prob (fun xs => η < |sampleMean X xs - μ.testAcceptance X|) ≤
        (μ.iid n).prob (fun xs => n * η <
          |∑ i, (bernoulliValue X (xs i) - μ.testAcceptance X)|) := by
      apply (μ.iid n).prob_mono
      intro xs h
      rw [centered_sum_eq X hn, abs_mul, abs_of_nonneg hn'.le]
      exact mul_lt_mul_of_pos_left h hn'
    _ ≤ 2 * Real.exp (-2 * n * η ^ 2) :=
      μ.iid_sum_abs_le_of_mgf _ n (μ.bernoulli_mgf_le X) η hη

/-- The same P7 conclusion under any ambient law with the required IID
sample marginal, without assumptions on other ambient outputs. -/
theorem bernoulli_hoeffding_of_marginal {W : Type*} [Fintype W]
    (ν : FiniteRealLaw W) (μ : FiniteRealLaw Ω) (X : Ω → Bool)
    (n : ℕ) (hn : 0 < n) (samples : W → Fin n → Ω)
    (hmarginal : ν.map samples = μ.iid n) (η : ℝ) (hη : 0 < η) :
    ν.prob (fun ω => η < |sampleMean X (samples ω) - μ.testAcceptance X|) ≤
      2 * Real.exp (-2 * n * η ^ 2) := by
  rw [← prob_map ν samples
    (fun xs => η < |sampleMean X xs - μ.testAcceptance X|), hmarginal]
  exact μ.iid_bernoulli_hoeffding X n hn η hη

/-- P7 after averaging the fixed-context inequality. Samples are independent
only conditionally on the context; no unconditional independence is asserted. -/
theorem conditional_iid_bernoulli_hoeffding (μ : FiniteRealLaw A)
    (K : A → FiniteRealLaw B) (X : A → B → Bool)
    (n : ℕ) (hn : 0 < n) (η : ℝ) (hη : 0 < η) :
    (μ.joint (fun a => (K a).iid n)).prob (fun outcome =>
      η < |sampleMean (X outcome.1) outcome.2 -
        (K outcome.1).testAcceptance (X outcome.1)|) ≤
      2 * Real.exp (-2 * n * η ^ 2) := by
  rw [prob_joint]
  exact μ.expect_le_const (fun a => (K a).iid_bernoulli_hoeffding (X a) n hn η hη)

/-- Union over arbitrary correlated probes. Only each individual probe's
marginal law must be the fresh IID experiment; probes need not be independent. -/
theorem prob_exists_bernoulli_deviation_le {I W : Type*} [Fintype I] [Fintype W]
    (ν : FiniteRealLaw W) (K : I → FiniteRealLaw Ω) (X : I → Ω → Bool)
    (n : ℕ) (hn : 0 < n) (samples : I → W → Fin n → Ω)
    (hmarginal : ∀ j, ν.map (samples j) = (K j).iid n)
    (η : ℝ) (hη : 0 < η) :
    ν.prob (fun ω => ∃ j,
      η < |sampleMean (X j) (samples j ω) - (K j).testAcceptance (X j)|) ≤
      2 * (Fintype.card I : ℝ) * Real.exp (-2 * n * η ^ 2) := by
  calc
    ν.prob (fun ω => ∃ j,
        η < |sampleMean (X j) (samples j ω) - (K j).testAcceptance (X j)|) ≤
        ∑ j, ν.prob (fun ω =>
          η < |sampleMean (X j) (samples j ω) - (K j).testAcceptance (X j)|) :=
      ν.prob_exists_le_sum _
    _ ≤ ∑ _j : I, 2 * Real.exp (-2 * n * η ^ 2) := by
      apply Finset.sum_le_sum
      intro j _
      exact ν.bernoulli_hoeffding_of_marginal (K j) (X j) n hn (samples j)
        (hmarginal j) η hη
    _ = 2 * (Fintype.card I : ℝ) * Real.exp (-2 * n * η ^ 2) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

/-- Context-dependent probes, allowing arbitrary correlation between probe
batches after their separate conditional IID marginal laws have been proved. -/
theorem conditional_probe_union_hoeffding {I W : Type*} [Fintype I] [Fintype W]
    (μ : FiniteRealLaw A) (Run : A → FiniteRealLaw W)
    (K : A → I → FiniteRealLaw Ω) (X : A → I → Ω → Bool)
    (n : ℕ) (hn : 0 < n) (samples : A → I → W → Fin n → Ω)
    (hmarginal : ∀ a j, (Run a).map (samples a j) = (K a j).iid n)
    (η : ℝ) (hη : 0 < η) :
    (μ.joint Run).prob (fun outcome => ∃ j,
      η < |sampleMean (X outcome.1 j) (samples outcome.1 j outcome.2) -
        (K outcome.1 j).testAcceptance (X outcome.1 j)|) ≤
      2 * (Fintype.card I : ℝ) * Real.exp (-2 * n * η ^ 2) := by
  rw [prob_joint]
  exact μ.expect_le_const (fun a => (Run a).prob_exists_bernoulli_deviation_le
    (K a) (X a) n hn (samples a) (hmarginal a) η hη)

end FiniteRealLaw
end NuSeal
