import Theoretical.Probability.AffineHash
import MathlibImports

/-!
Finite retained-solution counts and their exact first and factorial second
moments. These lemmas expand the actual counts into indicators; no moment
premise is postulated. `IsolationMenu` instantiates them with the uniform
binary affine matrix-and-offset experiment.
-/
open scoped BigOperators

namespace NuSeal
namespace FiniteRealLaw

variable {Ω A : Type*}

/-- The number of solutions retained by an outcome of the experiment. -/
noncomputable def retainedCount (W : Finset A) (retained : Ω → A → Prop) (ω : Ω) : ℕ := by
  classical
  exact (W.filter (retained ω)).card

/-- The solution count is exactly the sum of its retention indicators. -/
theorem retainedCount_eq_sum (W : Finset A) (retained : Ω → A → Prop) (ω : Ω) :
    (retainedCount W retained ω : ℝ) =
      ∑ x ∈ W, indicator (fun ω => retained ω x) ω := by
  classical
  simp only [indicator, Finset.sum_boole, retainedCount]

/-- Ordered distinct retained pairs are exactly the off-diagonal of the
retained set. The identity also covers zero or one retained solutions. -/
theorem retainedCount_factorial_eq_sum [DecidableEq A] (W : Finset A)
    (retained : Ω → A → Prop) (ω : Ω) :
    (retainedCount W retained ω : ℝ) * ((retainedCount W retained ω : ℝ) - 1) =
      ∑ xy ∈ W.offDiag, indicator (fun ω => retained ω xy.1 ∧ retained ω xy.2) ω := by
  classical
  have hfilter : W.offDiag.filter (fun xy => retained ω xy.1 ∧ retained ω xy.2) =
      (W.filter (retained ω)).offDiag := by
    ext xy
    simp only [Finset.mem_filter, Finset.mem_offDiag]
    tauto
  have hi : ∀ xy : A × A, indicator (fun ω => retained ω xy.1 ∧ retained ω xy.2) ω =
      if retained ω xy.1 ∧ retained ω xy.2 then (1 : ℝ) else 0 := by
    intro xy
    by_cases h : retained ω xy.1 ∧ retained ω xy.2 <;> simp [h]
  simp_rw [hi]
  rw [Finset.sum_boole, hfilter, Finset.offDiag_card]
  rw [Nat.cast_sub (Nat.le_mul_self _)]
  simp only [Nat.cast_mul, retainedCount]
  ring

variable [Fintype Ω]

/-- Finite linearity of expectation, including a finite solution set rather
than requiring a uniform or independent solution distribution. -/
theorem expect_finset_sum (law : FiniteRealLaw Ω) (W : Finset A) (f : A → Ω → ℝ) :
    law.expect (fun ω => ∑ x ∈ W, f x ω) = ∑ x ∈ W, law.expect (f x) := by
  simp only [expect, Finset.mul_sum]
  exact Finset.sum_comm

/-- Exact first moment from the actual one-point retention probabilities. -/
theorem retainedCount_expect (law : FiniteRealLaw Ω) (W : Finset A)
    (retained : Ω → A → Prop) (ρ : ℝ)
    (hone : ∀ x ∈ W, law.prob (fun ω => retained ω x) = ρ) :
    law.expect (fun ω => (retainedCount W retained ω : ℝ)) = (W.card : ℝ) * ρ := by
  calc
    _ = law.expect (fun ω => ∑ x ∈ W, indicator (fun ω => retained ω x) ω) :=
      law.expect_congr (retainedCount_eq_sum W retained)
    _ = ∑ x ∈ W, law.prob (fun ω => retained ω x) :=
      law.expect_finset_sum W _
    _ = ∑ _x ∈ W, ρ := Finset.sum_congr rfl hone
    _ = (W.card : ℝ) * ρ := by simp

/-- Exact factorial second moment from actual distinct-pair retention laws.
The factor `s(s−1)` is proved by counting ordered distinct solution pairs. -/
theorem retainedCount_factorial_expect (law : FiniteRealLaw Ω) (W : Finset A)
    (retained : Ω → A → Prop) (ρ : ℝ)
    (hpair : ∀ x ∈ W, ∀ y ∈ W, x ≠ y →
      law.prob (fun ω => retained ω x ∧ retained ω y) = ρ ^ 2) :
    law.expect (fun ω => (retainedCount W retained ω : ℝ) *
      ((retainedCount W retained ω : ℝ) - 1)) =
      (W.card : ℝ) * ((W.card : ℝ) - 1) * ρ ^ 2 := by
  classical
  calc
    _ = law.expect (fun ω => ∑ xy ∈ W.offDiag,
        indicator (fun ω => retained ω xy.1 ∧ retained ω xy.2) ω) :=
      law.expect_congr (retainedCount_factorial_eq_sum W retained)
    _ = ∑ xy ∈ W.offDiag, law.prob (fun ω => retained ω xy.1 ∧ retained ω xy.2) :=
      law.expect_finset_sum W.offDiag _
    _ = ∑ _xy ∈ W.offDiag, ρ ^ 2 := by
      apply Finset.sum_congr rfl
      intro xy hxy
      obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hxy
      exact hpair xy.1 hx xy.2 hy hne
    _ = (W.offDiag.card : ℝ) * ρ ^ 2 := by simp
    _ = (W.card : ℝ) * ((W.card : ℝ) - 1) * ρ ^ 2 := by
      rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
      simp only [Nat.cast_mul]
      ring

/-- The factorial second moment is bounded by the square of the actual mean.
The only probabilistic premise is the pair retention identity. -/
theorem retainedCount_factorial_le_mean_sq (law : FiniteRealLaw Ω) (W : Finset A)
    (retained : Ω → A → Prop) (ρ : ℝ)
    (hpair : ∀ x ∈ W, ∀ y ∈ W, x ≠ y →
      law.prob (fun ω => retained ω x ∧ retained ω y) = ρ ^ 2) :
    law.expect (fun ω => (retainedCount W retained ω : ℝ) *
      ((retainedCount W retained ω : ℝ) - 1)) ≤ ((W.card : ℝ) * ρ) ^ 2 := by
  rw [law.retainedCount_factorial_expect W retained ρ hpair]
  have hnonneg : 0 ≤ (W.card : ℝ) * ρ ^ 2 :=
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  nlinarith

end FiniteRealLaw

/-- Number of source solutions retained by a selected prefix of the full
uniform binary matrix-and-offset tape. -/
noncomputable def affineRetainedCount {ell L : ℕ} (W : Finset (BinaryWord ell))
    (j : ℕ) (hj : j ≤ L) (t : AffineHashTape ell L) : ℕ :=
  FiniteRealLaw.retainedCount W (fun t x => affineHashPrefix j hj t x = 0) t

/-- P10's first moment under the actual affine tape law. -/
theorem affineRetainedCount_expect {ell L : ℕ} (W : Finset (BinaryWord ell))
    (j : ℕ) (hj : j ≤ L) :
    (FiniteRealLaw.uniform (AffineHashTape ell L)).expect
      (fun t => (affineRetainedCount W j hj t : ℝ)) =
        (W.card : ℝ) * (1 / 2 : ℝ) ^ j := by
  apply FiniteRealLaw.retainedCount_expect
  intro x _
  exact affineHashPrefix_retention_prob j hj x

/-- P10's exact factorial second moment, with both retained inputs evaluated
on the same actual sampled affine tape. -/
theorem affineRetainedCount_factorial_expect {ell L : ℕ} (W : Finset (BinaryWord ell))
    (j : ℕ) (hj : j ≤ L) :
    (FiniteRealLaw.uniform (AffineHashTape ell L)).expect
      (fun t => (affineRetainedCount W j hj t : ℝ) *
        ((affineRetainedCount W j hj t : ℝ) - 1)) =
      (W.card : ℝ) * ((W.card : ℝ) - 1) * (1 / 2 : ℝ) ^ (2 * j) := by
  have h := FiniteRealLaw.retainedCount_factorial_expect
    (FiniteRealLaw.uniform (AffineHashTape ell L)) W
    (fun t x => affineHashPrefix j hj t x = 0) ((1 / 2 : ℝ) ^ j) (by
      intro x _ y _ hxy
      rw [affineHashPrefix_pair_retention_prob j hj x y hxy]
      rw [← pow_mul, Nat.mul_comm j 2])
  simpa only [affineRetainedCount, ← pow_mul, Nat.mul_comm j 2] using h

/-- The actual affine factorial moment is at most the square of its mean. -/
theorem affineRetainedCount_factorial_le_mean_sq {ell L : ℕ}
    (W : Finset (BinaryWord ell)) (j : ℕ) (hj : j ≤ L) :
    (FiniteRealLaw.uniform (AffineHashTape ell L)).expect
      (fun t => (affineRetainedCount W j hj t : ℝ) *
        ((affineRetainedCount W j hj t : ℝ) - 1)) ≤
      ((W.card : ℝ) * (1 / 2 : ℝ) ^ j) ^ 2 := by
  apply FiniteRealLaw.retainedCount_factorial_le_mean_sq
  intro x _ y _ hxy
  rw [affineHashPrefix_pair_retention_prob j hj x y hxy]
  rw [← pow_mul, Nat.mul_comm j 2]

end NuSeal
