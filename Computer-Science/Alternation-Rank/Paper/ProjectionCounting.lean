import Paper.ProjectionModel
import Theoretical.Quantum.QuantumHybrid
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped BigOperators

namespace NPOracle

theorem exclusive_count_difference {T : Type} [DecidableEq T] (correct wrong : Finset T) :
    (correct.card : ℤ) - wrong.card = ((correct \ wrong).card : ℤ) - (wrong \ correct).card := by
  have h₁ := Finset.card_sdiff_add_card_inter correct wrong
  have h₂ := Finset.card_sdiff_add_card_inter wrong correct
  rw [Finset.inter_comm wrong correct] at h₂
  omega

/-- Relative errors are charged to the two projection counts. A normalized
exclusive gap stays positive even when their union is a rare event. -/
theorem projection_comparison_survives {T : Type} [DecidableEq T] (correct wrong : Finset T)
    (estCorrect estWrong ξ δ : ℝ) (hδ : 0 < δ) (hξ : 0 ≤ ξ) (hsmall : ξ ≤ δ / 4)
    (hun : (correct ∪ wrong).Nonempty)
    (hgap : δ * ((correct ∪ wrong).card : ℝ) ≤ (correct.card : ℝ) - wrong.card)
    (h₁ : |estCorrect - (correct.card : ℝ)| ≤ ξ * correct.card)
    (h₂ : |estWrong - (wrong.card : ℝ)| ≤ ξ * wrong.card) :
    estWrong < estCorrect := by
  let U := ((correct ∪ wrong).card : ℝ)
  have hu : 0 < U := Nat.cast_pos.mpr (Finset.card_pos.mpr hun)
  have hC : ξ * (correct.card : ℝ) ≤ δ / 4 * U := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hsmall hu.le)
    exact mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_left)) hξ
  have hW : ξ * (wrong.card : ℝ) ≤ δ / 4 * U := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hsmall hu.le)
    exact mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_right)) hξ
  have h₃ := (abs_le.mp h₁).1
  have h₄ := (abs_le.mp h₂).2
  change δ * U ≤ _ at hgap
  nlinarith only [hgap, hC, hW, h₃, h₄, mul_pos hδ hu]

/-- P2's hash-bucket estimate from its first and second moments. -/
theorem hash_bucket_moment_bound {Ω : Type} [Fintype Ω] (prior : Ω → ℝ)
    (hprior : ∀ z, 0 ≤ prior z) (hnorm : ∑ z, prior z = 1)
    (load : Ω → Nat) (a : ℝ) (ha : 0 ≤ a)
    (hmean : ∑ z, prior z * load z = a)
    (hsecond : ∑ z, prior z * ((load z : ℝ) ^ 2) ≤ a + a ^ 2) :
    a / (1 + a) ≤ nonemptyBucketMass prior load ∧ nonemptyBucketMass prior load ≤ min 1 a := by
  let term (z : Ω) := if 0 < load z then (1 : ℝ) else 0
  let p (z : Ω) := Real.sqrt (prior z) * term z
  let q (z : Ω) := Real.sqrt (prior z) * (load z : ℝ)
  have hp : ∑ z, p z ^ 2 = nonemptyBucketMass prior load := by
    apply Finset.sum_congr rfl
    intro z _
    change p z ^ 2 = prior z * term z
    by_cases hg : 0 < load z <;> simp [p, term, hg, Real.sq_sqrt (hprior z)]
  have hq : ∑ z, q z ^ 2 = ∑ z, prior z * (load z : ℝ) ^ 2 := by
    apply Finset.sum_congr rfl
    intro z _
    dsimp only [q]
    rw [mul_pow, Real.sq_sqrt (hprior z)]
  have hpq : ∑ z, p z * q z = a := by
    rw [← hmean]
    apply Finset.sum_congr rfl
    intro z _
    have he : p z * q z = (Real.sqrt (prior z) ^ 2) * term z * load z := by
      dsimp [p, q]
      ring
    rw [he, Real.sq_sqrt (hprior z)]
    by_cases hz : 0 < load z
    · simp [term, hz]
    · have hzero : load z = 0 := by omega
      simp [hzero]
  have hu : 0 ≤ nonemptyBucketMass prior load := by
    rw [← hp]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p q
  rw [hp, hq, hpq] at hcs
  constructor
  · apply (div_le_iff₀ (by linarith)).mpr
    rcases ha.eq_or_lt with hz | hz
    · rw [← hz]
      nlinarith
    · have h := hcs.trans (mul_le_mul_of_nonneg_left hsecond hu)
      apply le_of_mul_le_mul_left (a := a) _ hz
      nlinarith only [h]
  · apply le_min
    · rw [← hnorm]
      exact Finset.sum_le_sum fun z _ => by
        change prior z * term z ≤ prior z
        by_cases hz : 0 < load z <;> simp [term, hz, hprior z]
    · rw [← hmean]
      apply Finset.sum_le_sum
      intro z _
      apply mul_le_mul_of_nonneg_left _ (hprior z)
      change term z ≤ (load z : ℝ)
      by_cases hz : 0 < load z
      · simpa [term, hz] using (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hz) : 1 ≤ load z)
      · simp [term, hz]

end NPOracle
