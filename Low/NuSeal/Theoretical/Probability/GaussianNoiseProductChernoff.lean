import Theoretical.Probability.GaussianNoiseProduct
import Theoretical.Probability.DiscreteGaussianMGF

/-! # Weighted Chernoff bounds for independent exact integer Gaussians

The product MGF is obtained by factoring absolutely convergent integer sums.
The scalar MGF is proved by Poisson summation, not imposed as a hypothesis.
-/
namespace NuSeal
open scoped BigOperators

namespace CountableRealLaw
variable {A : Type*}

theorem prob_mono (μ : CountableRealLaw A) {G H : A → Prop}
    (h : ∀ a, G a → H a) : μ.prob G ≤ μ.prob H := by
  classical
  apply Summable.tsum_le_tsum _ (μ.eventWeight_summable G) (μ.eventWeight_summable H)
  intro a
  by_cases hg : G a
  · simp [hg, h a hg]
  · by_cases hh : H a <;> simp [hg, hh, μ.nonneg]

/-- The union bound for countably supported laws. -/
theorem prob_or_le (μ : CountableRealLaw A) (G H : A → Prop) :
    μ.prob (fun a => G a ∨ H a) ≤ μ.prob G + μ.prob H := by
  classical
  rw [prob, prob, prob, ← (μ.eventWeight_summable G).tsum_add (μ.eventWeight_summable H)]
  apply Summable.tsum_le_tsum _ (@eventWeight_summable A μ (fun a => G a ∨ H a) (fun a => Classical.propDecidable _))
    ((μ.eventWeight_summable G).add (μ.eventWeight_summable H))
  intro a
  by_cases hg : G a <;> by_cases hh : H a <;> simp [hg, hh, μ.nonneg]

/-- Exponential Markov inequality, with the actual tilted summability obligation. -/
theorem chernoff_upper_le (μ : CountableRealLaw A) (f : A → ℝ) (r t : ℝ)
    (ht : 0 ≤ t) (hs : Summable (fun a => μ.weight a * Real.exp (t * f a))) :
    μ.prob (fun a => r ≤ f a) ≤
      Real.exp (-t * r) * μ.expect (fun a => Real.exp (t * f a)) := by
  classical
  have hp : ∀ a, (if r ≤ f a then μ.weight a else 0) * Real.exp (t * r) ≤
      μ.weight a * Real.exp (t * f a) := by
    intro a
    by_cases h : r ≤ f a
    · simp only [ite_eq_left h]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht)) (μ.nonneg a)
    · simp [h, mul_nonneg (μ.nonneg a) (Real.exp_pos _).le]
  have h := Summable.tsum_le_tsum hp
    ((μ.eventWeight_summable (fun a => r ≤ f a)).mul_right _) hs
  rw [tsum_mul_right] at h
  have h' := (le_div_iff₀ (Real.exp_pos (t * r))).mpr h
  calc
    μ.prob (fun a => r ≤ f a) ≤ μ.expect (fun a => Real.exp (t * f a)) /
        Real.exp (t * r) := h'
    _ = _ := by rw [div_eq_mul_inv, ← Real.exp_neg, neg_mul, mul_comm]

/-- Optimization at `t = r/v`; this lemma's MGF premises are discharged below
for the explicit integer Gaussian product. -/
theorem upper_tail_le_of_mgf (μ : CountableRealLaw A) (f : A → ℝ) (v r : ℝ)
    (hv : 0 < v) (hr : 0 ≤ r)
    (hs : ∀ t : ℝ, Summable (fun a => μ.weight a * Real.exp (t * f a)))
    (hm : ∀ t : ℝ, μ.expect (fun a => Real.exp (t * f a)) ≤ Real.exp (v * t ^ 2 / 2)) :
    μ.prob (fun a => r ≤ f a) ≤ Real.exp (-r ^ 2 / (2 * v)) := by
  calc
    μ.prob (fun a => r ≤ f a) ≤
        Real.exp (-(r / v) * r) * μ.expect (fun a => Real.exp ((r / v) * f a)) :=
      μ.chernoff_upper_le f r (r / v) (div_nonneg hr hv.le) (hs _)
    _ ≤ Real.exp (-(r / v) * r) * Real.exp (v * (r / v) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (hm _) (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring

/-- Two-sided optimized Chernoff bound, without an independence assumption at
this generic stage. Independence is proved through the concrete product below. -/
theorem abs_tail_le_of_mgf (μ : CountableRealLaw A) (f : A → ℝ) (v r : ℝ)
    (hv : 0 < v) (hr : 0 ≤ r)
    (hs : ∀ t : ℝ, Summable (fun a => μ.weight a * Real.exp (t * f a)))
    (hm : ∀ t : ℝ, μ.expect (fun a => Real.exp (t * f a)) ≤ Real.exp (v * t ^ 2 / 2)) :
    μ.prob (fun a => r ≤ |f a|) ≤ 2 * Real.exp (-r ^ 2 / (2 * v)) := by
  have hsn : ∀ t : ℝ, Summable (fun a => μ.weight a * Real.exp (t * (-f a))) := by
    intro t
    simpa only [mul_neg, neg_mul] using hs (-t)
  have hmn : ∀ t : ℝ, μ.expect (fun a => Real.exp (t * (-f a))) ≤ Real.exp (v * t ^ 2 / 2) := by
    intro t
    simpa only [mul_neg, neg_mul, neg_sq] using hm (-t)
  calc
    μ.prob (fun a => r ≤ |f a|) ≤ μ.prob (fun a => r ≤ f a ∨ r ≤ -f a) := by
      apply μ.prob_mono
      intro a ha
      rcases le_abs.mp ha with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    _ ≤ μ.prob (fun a => r ≤ f a) + μ.prob (fun a => r ≤ -f a) := μ.prob_or_le _ _
    _ ≤ 2 * Real.exp (-r ^ 2 / (2 * v)) := by
      have hu := μ.upper_tail_le_of_mgf f v r hv hr hs hm
      have hl := μ.upper_tail_le_of_mgf (fun a => -f a) v r hv hr hsn hmn
      linarith

end CountableRealLaw

namespace InnerMatrixScheme

/-- A real linear form in the entire integer noise vector. -/
noncomputable def weightedNoiseSum {d : Nat} (a : Fin d → ℝ) (x : Fin d → Int) : ℝ :=
  ∑ i, a i * (x i : ℝ)

/-- Finite exponential factorization, before taking the countable expectation. -/
theorem exp_weightedNoiseSum {d : Nat} (a : Fin d → ℝ) (x : Fin d → Int) (t : ℝ) :
    Real.exp (t * weightedNoiseSum a x) = ∏ i, Real.exp ((t * a i) * (x i : ℝ)) := by
  unfold weightedNoiseSum
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  ring

/-- Absolute convergence of the actual product MGF. -/
theorem gaussian_product_mgf_summable (n : Nat) (hn : 0 < n) (d : Nat)
    (a : Fin d → ℝ) (t : ℝ) :
    Summable (fun x => ((gaussianLaw n hn).productPower d).weight x *
      Real.exp (t * weightedNoiseSum a x)) := by
  simp_rw [exp_weightedNoiseSum]
  exact CountableRealLaw.productPower_summable_mul_factor (gaussianLaw n hn) d
    (fun i j => Real.exp ((t * a i) * (j : ℝ)))
    (fun i => idealGaussianWeight_mgf_summable n hn (t * a i))

/-- The weighted product MGF follows from the exact scalar theorem and
factorization of absolutely convergent sums. -/
theorem gaussian_product_mgf_le (n : Nat) (hn : 0 < n) (d : Nat)
    (a : Fin d → ℝ) (t : ℝ) :
    ((gaussianLaw n hn).productPower d).expect (fun x => Real.exp (t * weightedNoiseSum a x)) ≤
      Real.exp (((n : ℝ) ^ 2 * ∑ i, (a i) ^ 2) * t ^ 2 / 2) := by
  simp_rw [exp_weightedNoiseSum]
  rw [CountableRealLaw.productPower_expect_mul_factor (gaussianLaw n hn) d
    (fun i j => Real.exp ((t * a i) * (j : ℝ)))
    (fun i => idealGaussianWeight_mgf_summable n hn (t * a i))]
  calc
    _ ≤ ∏ i, Real.exp ((n : ℝ) ^ 2 * (t * a i) ^ 2 / 2) := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact tsum_nonneg fun j => mul_nonneg (idealGaussianWeight_nonneg n hn j)
          (Real.exp_pos _).le
      · intro i _
        exact idealGaussianWeight_mgf_le n hn (t * a i)
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      calc
        _ = ∑ i, ((n : ℝ) ^ 2 * t ^ 2 / 2) * (a i) ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by rw [← Finset.mul_sum]; ring

/-- Optimized one-sided bound for the explicit all-integer Gaussian product.
The zero-coefficient case is included and has right-hand side one. -/
theorem gaussian_product_weighted_upper_tail_le (n : Nat) (hn : 0 < n) (d : Nat)
    (a : Fin d → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    ((gaussianLaw n hn).productPower d).prob (fun x => r ≤ weightedNoiseSum a x) ≤
      Real.exp (-r ^ 2 / (2 * ((n : ℝ) ^ 2 * ∑ i, (a i) ^ 2))) := by
  let v := (n : ℝ) ^ 2 * ∑ i, (a i) ^ 2
  have hv0 : 0 ≤ v := mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  by_cases hv : 0 < v
  · exact CountableRealLaw.upper_tail_le_of_mgf _ _ v r hv hr
      (gaussian_product_mgf_summable n hn d a) (gaussian_product_mgf_le n hn d a)
  · have he : v = 0 := le_antisymm (le_of_not_gt hv) hv0
    change _ ≤ Real.exp (-r ^ 2 / (2 * v))
    rw [he, mul_zero, div_zero, Real.exp_zero]
    exact CountableRealLaw.prob_le_one _ _

/-- Optimized two-sided bound, with variance proxy exactly `n² * ∑ aᵢ²`. -/
theorem gaussian_product_weighted_abs_tail_le (n : Nat) (hn : 0 < n) (d : Nat)
    (a : Fin d → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    ((gaussianLaw n hn).productPower d).prob (fun x => r ≤ |weightedNoiseSum a x|) ≤
      2 * Real.exp (-r ^ 2 / (2 * ((n : ℝ) ^ 2 * ∑ i, (a i) ^ 2))) := by
  let v := (n : ℝ) ^ 2 * ∑ i, (a i) ^ 2
  have hv0 : 0 ≤ v := mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  by_cases hv : 0 < v
  · exact CountableRealLaw.abs_tail_le_of_mgf _ _ v r hv hr
      (gaussian_product_mgf_summable n hn d a) (gaussian_product_mgf_le n hn d a)
  · have he : v = 0 := le_antisymm (le_of_not_gt hv) hv0
    change _ ≤ 2 * Real.exp (-r ^ 2 / (2 * v))
    rw [he, mul_zero, div_zero, Real.exp_zero, mul_one]
    exact (CountableRealLaw.prob_le_one _ _).trans (by norm_num)

/-- The actual finite-table noise product inherits the exact weighted tail,
with only its proved `d * 2⁻⁴ⁿ` statistical error added. -/
theorem actualNoise_product_weighted_abs_tail_le (c : Config) (hn : 16 ≤ c.n) (d : Nat)
    (a : Fin d → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    ((actualNoiseLaw c).productPower d).prob (fun x => r ≤ |weightedNoiseSum a x|) ≤
      2 * Real.exp (-r ^ 2 / (2 * ((c.n : ℝ) ^ 2 * ∑ i, (a i) ^ 2))) +
        (d : ℝ) * ((2 : ℝ) ^ (4 * c.n))⁻¹ := by
  have he := actualNoise_product_gaussian_event_error c hn d
    (fun x => r ≤ |weightedNoiseSum a x|)
  have ht := gaussian_product_weighted_abs_tail_le c.n (by omega) d a r hr
  have hab := le_abs_self (((actualNoiseLaw c).productPower d).prob
    (fun x => r ≤ |weightedNoiseSum a x|) -
      ((gaussianLaw c.n (by omega)).productPower d).prob
        (fun x => r ≤ |weightedNoiseSum a x|))
  linarith

/-- The same exact Gaussian tail using any proved upper bound for the squared
coefficient norm. This matches scheme-level bounds such as `1 + K₀`. -/
theorem gaussian_product_weighted_abs_tail_le_sqNormBound (n : Nat) (hn : 0 < n)
    (d : Nat) (a : Fin d → ℝ) (S r : ℝ) (hS : 0 < S)
    (ha : (∑ i, (a i) ^ 2) ≤ S) (hr : 0 ≤ r) :
    ((gaussianLaw n hn).productPower d).prob (fun x => r ≤ |weightedNoiseSum a x|) ≤
      2 * Real.exp (-r ^ 2 / (2 * ((n : ℝ) ^ 2 * S))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply CountableRealLaw.abs_tail_le_of_mgf _ _ ((n : ℝ) ^ 2 * S) r
    (mul_pos (sq_pos_of_pos hn') hS) hr (gaussian_product_mgf_summable n hn d a)
  intro t
  apply (gaussian_product_mgf_le n hn d a t).trans
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (sq_nonneg _)) (sq_nonneg t))
    (by norm_num)

/-- Actual finite-table product tail with a proved coefficient-norm upper bound. -/
theorem actualNoise_product_weighted_abs_tail_le_sqNormBound (c : Config) (hn : 16 ≤ c.n)
    (d : Nat) (a : Fin d → ℝ) (S r : ℝ) (hS : 0 < S)
    (ha : (∑ i, (a i) ^ 2) ≤ S) (hr : 0 ≤ r) :
    ((actualNoiseLaw c).productPower d).prob (fun x => r ≤ |weightedNoiseSum a x|) ≤
      2 * Real.exp (-r ^ 2 / (2 * ((c.n : ℝ) ^ 2 * S))) +
        (d : ℝ) * ((2 : ℝ) ^ (4 * c.n))⁻¹ := by
  have he := actualNoise_product_gaussian_event_error c hn d
    (fun x => r ≤ |weightedNoiseSum a x|)
  have ht := gaussian_product_weighted_abs_tail_le_sqNormBound c.n (by omega) d a S r hS ha hr
  have hab := le_abs_self (((actualNoiseLaw c).productPower d).prob
    (fun x => r ≤ |weightedNoiseSum a x|) -
      ((gaussianLaw c.n (by omega)).productPower d).prob
        (fun x => r ≤ |weightedNoiseSum a x|))
  linarith

end InnerMatrixScheme
end NuSeal
