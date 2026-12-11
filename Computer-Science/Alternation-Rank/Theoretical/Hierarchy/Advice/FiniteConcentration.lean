import Theoretical.Witness.WitnessProbability
import Theoretical.Hierarchy.Advice.FiniteConcentrationModel
import Mathlib.Analysis.Complex.Exponential

open scoped BigOperators

namespace NPOracle.FiniteConcentration

variable {A : Type} [Fintype A] [Nonempty A]

theorem uniform_mean_unit_interval (X : A → ℝ) (h₀ : ∀ a, 0 ≤ X a) (h₁ : ∀ a, X a ≤ 1) :
    0 ≤ uniformMean X ∧ uniformMean X ≤ 1 := by
  unfold uniformMean
  constructor
  · exact Finset.sum_nonneg fun a _ => mul_nonneg (uniformPrior_nonneg a) (h₀ a)
  · calc
      _ ≤ ∑ a : A, uniformPrior A a * 1 := Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (h₁ a) (uniformPrior_nonneg a)
      _ = _ := by simp [uniformPrior_total]

private theorem mean_centered_exp (X : A → ℝ) (h₀ : ∀ a, 0 ≤ X a) (h₁ : ∀ a, X a ≤ 1)
    (s : ℝ) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    (∑ a, uniformPrior A a * Real.exp (s * (X a - uniformMean X))) ≤ Real.exp (s ^ 2) := by
  let μ := uniformMean X
  have hμ := uniform_mean_unit_interval X h₀ h₁
  have hb (a : A) : |X a - μ| ≤ 1 := abs_le.mpr
    ⟨by linarith only [h₀ a, hμ.2], by linarith only [h₁ a, hμ.1]⟩
  have hexp (a : A) :
      Real.exp (s * (X a - μ)) ≤ 1 + s * (X a - μ) + s ^ 2 := by
    have hab : |s * (X a - μ)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hs₀]
      exact (mul_le_mul_of_nonneg_left (hb a) hs₀).trans (by simpa)
    have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hab)).2
    have hsq : (s * (X a - μ)) ^ 2 ≤ s ^ 2 := by
      simpa only [one_pow, ← sq_abs (X a - μ), mul_pow, mul_one] using
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hb a) 2) (sq_nonneg s)
    linarith only [he, hsq]
  have hcent : (∑ a : A, uniformPrior A a * (X a - μ)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul _ _ μ,
      uniformPrior_total A, one_mul]
    exact sub_self (uniformMean X)
  calc
    _ ≤ ∑ a : A, uniformPrior A a * (1 + s * (X a - μ) + s ^ 2) :=
      Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hexp a) (uniformPrior_nonneg a))
    _ = 1 + s ^ 2 := by
      simp only [mul_add, mul_one, Finset.sum_add_distrib, ← Finset.sum_mul _ _ (s ^ 2),
        uniformPrior_total A, one_mul, mul_left_comm _ s (X _ - μ), ← Finset.mul_sum, hcent, mul_zero, add_zero]
    _ ≤ _ := by simpa only [add_comm] using Real.add_one_le_exp (s ^ 2)

omit [Nonempty A] in
private theorem uniform_product_exp {t : Nat} (f : A → ℝ) :
    (∑ tape : Fin t → A, uniformPrior _ tape * Real.exp (∑ i : Fin t, f (tape i))) =
      (∑ a : A, uniformPrior A a * Real.exp (f a)) ^ t := by
  classical
  calc
    _ = ∑ tape : Fin t → A, ∏ i : Fin t, (uniformPrior A (tape i) * Real.exp (f (tape i))) := by
      apply Finset.sum_congr rfl
      intro tape _
      rw [Real.exp_sum, Finset.prod_mul_distrib]
      congr 1
      simp [uniformPrior]
    _ = ∏ _ : Fin t, ∑ a : A, uniformPrior A a * Real.exp (f a) :=
      (Fintype.prod_sum (ι := Fin t) (κ := fun _ => A)
        (fun _ a => uniformPrior A a * Real.exp (f a))).symm
    _ = _ := by simp

/-- Exponential concentration for independent uniform samples of a
unit-interval score. This finite proof uses the elementary exponential
remainder inequality and factors the product sum directly. -/
theorem uniform_mean_upper_tail (X : A → ℝ) (h₀ : ∀ a, 0 ≤ X a) (h₁ : ∀ a, X a ≤ 1)
    (t : Nat) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    (eventCount (Fin t → A) (fun tape => ε * t ≤ ∑ i : Fin t, (X (tape i) - uniformMean X)) : ℝ) /
      Fintype.card (Fin t → A) ≤ Real.exp (-(ε ^ 2 * t / 4)) := by
  classical
  let Ω := Fin t → A
  let s := ε / 2
  let Y := fun a => X a - uniformMean X
  let E (tape : Ω) := ε * (t : ℝ) ≤ ∑ i : Fin t, Y (tape i)
  have hs₀ : 0 ≤ s := by dsimp [s]; linarith
  have hs₁ : s ≤ 1 := by dsimp [s]; linarith
  have hmoment : (∑ tape : Ω, uniformPrior Ω tape * Real.exp (s * ∑ i : Fin t, Y (tape i))) ≤
      Real.exp ((t : ℝ) * s ^ 2) := by
    simp_rw [Finset.mul_sum]
    rw [uniform_product_exp (fun a => s * Y a), Real.exp_nat_mul]
    apply pow_le_pow_left₀ (Finset.sum_nonneg fun a _ => mul_nonneg (uniformPrior_nonneg a) (Real.exp_pos _).le)
    exact mean_centered_exp X h₀ h₁ s hs₀ hs₁
  have hmark :
      ((eventCount Ω E : ℝ) / Fintype.card Ω) * Real.exp (s * (ε * t)) ≤
      ∑ tape : Ω, uniformPrior Ω tape * Real.exp (s * ∑ i : Fin t, Y (tape i)) := by
    rw [← uniformPrior_event E, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro tape _
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (uniformPrior_nonneg tape)
    by_cases he : E tape
    · rw [ite_eq_left he, one_mul]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left he hs₀)
    · simp [he, (Real.exp_pos _).le]
  change (eventCount Ω E : ℝ) / _ ≤ _
  calc
    _ ≤ Real.exp ((t : ℝ) * s ^ 2) / Real.exp (s * (ε * t)) :=
      (le_div_iff₀ (Real.exp_pos _)).mpr (hmark.trans hmoment)
    _ = _ := by rw [← Real.exp_sub]; congr 1; dsimp [s]; ring

theorem uniform_mean_lower_tail (X : A → ℝ) (h₀ : ∀ a, 0 ≤ X a) (h₁ : ∀ a, X a ≤ 1)
    (t : Nat) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    (eventCount (Fin t → A) (fun tape => ε * t ≤ ∑ i : Fin t, (uniformMean X - X (tape i))) : ℝ) /
      Fintype.card (Fin t → A) ≤ Real.exp (-(ε ^ 2 * t / 4)) := by
  let X' a := 1 - X a
  have hm : uniformMean X' = 1 - uniformMean X := by
    simp only [uniformMean, X', mul_sub, mul_one, Finset.sum_sub_distrib, uniformPrior_total A]
  have h := uniform_mean_upper_tail X' (fun a => sub_nonneg.mpr (h₁ a))
    (fun a => sub_le_self _ (h₀ a)) t ε hε₀ hε₁
  have he (a : A) : X' a - uniformMean X' = uniformMean X - X a := by rw [hm]; dsimp [X']; ring
  simpa only [he] using h

end NPOracle.FiniteConcentration
