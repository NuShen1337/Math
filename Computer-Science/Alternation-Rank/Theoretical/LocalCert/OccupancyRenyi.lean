import Theoretical.LocalCert.OccupancyRenyiModel

open scoped BigOperators

namespace NPOracle.Occupancy

variable {Ω : Type}

private theorem eventMean_nonneg (s : Finset Ω) {prior density : Ω → ℝ}
    (hp : ∀ x, 0 ≤ prior x) (hd : ∀ x, 0 ≤ density x) :
    0 ≤ eventMean s prior density :=
  Finset.sum_nonneg (fun x _ => mul_nonneg (hp x) (hd x))

private theorem eventPrior_nonneg (s : Finset Ω) {prior : Ω → ℝ} (hp : ∀ x, 0 ≤ prior x) :
    0 ≤ eventPrior s prior := Finset.sum_nonneg (fun x _ => hp x)

private theorem zero_eventMean (s : Finset Ω) {prior density : Ω → ℝ}
    (hp : ∀ x, 0 ≤ prior x) (h : eventPrior s prior = 0) : eventMean s prior density = 0 := by
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hp x)).mp h
  exact Finset.sum_eq_zero (fun x hx => by rw [hz x hx, zero_mul])

private theorem event_moment_le {α : ℝ} (hα : 1 < α) (s : Finset Ω) {prior density : Ω → ℝ}
    (hp : ∀ x, 0 ≤ prior x) (hd : ∀ x, 0 ≤ density x) :
    eventMean s prior density ^ α * eventPrior s prior ^ (1 - α) ≤
      eventMean s prior (fun x => density x ^ α) := by
  by_cases hb₀ : eventPrior s prior = 0
  · rw [zero_eventMean s hp hb₀, Real.zero_rpow (by linarith : α ≠ 0), zero_mul]
    exact eventMean_nonneg s hp (fun x => Real.rpow_nonneg (hd x) _)
  have hb : 0 < eventPrior s prior := lt_of_le_of_ne (eventPrior_nonneg s hp) (Ne.symm hb₀)
  have weights : ∑ x ∈ s, prior x / eventPrior s prior = 1 := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact div_self hb.ne'
  have jensen := Real.rpow_arith_mean_le_arith_mean_rpow s
    (fun x => prior x / eventPrior s prior) density (fun x _ => div_nonneg (hp x) hb.le)
    weights (fun x _ => hd x) hα.le
  simp only [div_mul_eq_mul_div] at jensen
  simp only [div_eq_mul_inv, ← Finset.sum_mul] at jensen
  change (eventMean s prior density / eventPrior s prior) ^ α ≤
    eventMean s prior (fun x => density x ^ α) / eventPrior s prior at jensen
  rw [Real.div_rpow (eventMean_nonneg s hp hd) hb.le] at jensen
  calc
    _ = (eventMean s prior density ^ α / eventPrior s prior ^ α) * eventPrior s prior := by
      rw [Real.rpow_sub hb, Real.rpow_one]
      ring
    _ ≤ _ := (le_div_iff₀ hb).mp jensen

variable [Fintype Ω]

private theorem eventMean_compl [DecidableEq Ω] (s : Finset Ω) {prior density : Ω → ℝ}
    (h : mean prior density = 1) : eventMean sᶜ prior density = 1 - eventMean s prior density := by
  have partition := Finset.sum_add_sum_compl s (fun x => prior x * density x)
  rw [← mean, h] at partition
  unfold eventMean
  linarith

private theorem eventPrior_compl [DecidableEq Ω] (s : Finset Ω) {prior : Ω → ℝ}
    (h : mean prior (fun _ => 1) = 1) : eventPrior sᶜ prior = 1 - eventPrior s prior := by
  simpa [eventPrior, eventMean] using eventMean_compl s h

/-- The event mass is bounded by the full power moment and the prior event mass. -/
theorem renyi_event_bound {α : ℝ} (hα : 1 < α) (s : Finset Ω) {prior density : Ω → ℝ}
    (hp : ∀ x, 0 ≤ prior x) (hd : ∀ x, 0 ≤ density x) :
    eventMean s prior density ≤
      renyiMoment α prior density ^ (1 / α) * eventPrior s prior ^ ((α - 1) / α) := by
  have hK : 0 ≤ renyiMoment α prior density := eventMean_nonneg Finset.univ hp
    (fun x => Real.rpow_nonneg (hd x) _)
  by_cases hb₀ : eventPrior s prior = 0
  · rw [zero_eventMean s hp hb₀]
    exact mul_nonneg (Real.rpow_nonneg hK _) (Real.rpow_nonneg (eventPrior_nonneg s hp) _)
  have hb : 0 < eventPrior s prior := lt_of_le_of_ne (eventPrior_nonneg s hp) (Ne.symm hb₀)
  have total : eventMean s prior (fun x => density x ^ α) ≤ renyiMoment α prior density :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun x _ _ => mul_nonneg (hp x) (Real.rpow_nonneg (hd x) _))
  have hpow : eventMean s prior density ^ α ≤
      renyiMoment α prior density * eventPrior s prior ^ (α - 1) := by
    have bound := mul_le_mul_of_nonneg_right ((event_moment_le hα s hp hd).trans total)
      (Real.rpow_nonneg hb.le (α - 1))
    rwa [mul_assoc, ← Real.rpow_add hb, show 1 - α + (α - 1) = 0 by ring, Real.rpow_zero, mul_one] at bound
  have small := Real.rpow_le_rpow (Real.rpow_nonneg (eventMean_nonneg s hp hd) _) hpow
    (show 0 ≤ 1 / α by positivity)
  rw [← Real.rpow_mul (eventMean_nonneg s hp hd), mul_one_div_cancel (by linarith : α ≠ 0),
    Real.rpow_one, Real.mul_rpow hK (Real.rpow_nonneg hb.le _), ← Real.rpow_mul hb.le, mul_one_div] at small
  exact small

/-- Applying Jensen on the event and its complement gives the two-point
power moment bound for the deterministic map to the event indicator. -/
theorem renyi_binary_moment {α : ℝ} (hα : 1 < α) (s : Finset Ω) {prior density : Ω → ℝ}
    (hp : ∀ x, 0 ≤ prior x) (hd : ∀ x, 0 ≤ density x)
    (hprior : mean prior (fun _ => 1) = 1) (hdensity : mean prior density = 1) :
    bernoulliMoment α (eventPrior s prior) (eventMean s prior density) ≤ renyiMoment α prior density := by
  classical
  have first := event_moment_le hα s hp hd
  have last := event_moment_le hα sᶜ hp hd
  have pair := add_le_add first last
  rw [eventPrior_compl s hprior, eventMean_compl s hdensity] at pair
  exact pair.trans_eq (Finset.sum_add_sum_compl s (fun x => prior x * density x ^ α))

theorem renyi_binary_divergence {α : ℝ} (hα : 1 < α) (s : Finset Ω) {prior density : Ω → ℝ}
    (hp : ∀ x, 0 ≤ prior x) (hd : ∀ x, 0 ≤ density x)
    (hprior : mean prior (fun _ => 1) = 1) (hdensity : mean prior density = 1) :
    Real.log (bernoulliMoment α (eventPrior s prior) (eventMean s prior density)) / (α - 1) ≤
      renyiDivergence α prior density := by
  classical
  have positive_prior (part : Finset Ω) (positive : 0 < eventMean part prior density) :
      0 < eventPrior part prior :=
    lt_of_le_of_ne (eventPrior_nonneg part hp) (fun eq => positive.ne' (zero_eventMean part hp eq.symm))
  have hpositive : 0 < bernoulliMoment α (eventPrior s prior) (eventMean s prior density) := by
    unfold bernoulliMoment
    rw [← eventPrior_compl s hprior, ← eventMean_compl s hdensity]
    by_cases hv : 0 < eventMean s prior density
    · exact add_pos_of_pos_of_nonneg
        (mul_pos (Real.rpow_pos_of_pos hv _) (Real.rpow_pos_of_pos (positive_prior s hv) _))
        (mul_nonneg (Real.rpow_nonneg (eventMean_nonneg sᶜ hp hd) _) (Real.rpow_nonneg (eventPrior_nonneg sᶜ hp) _))
    · have hv₀ : eventMean s prior density = 0 := le_antisymm (not_lt.mp hv) (eventMean_nonneg s hp hd)
      have hc : 0 < eventMean sᶜ prior density := by rw [eventMean_compl s hdensity, hv₀]; norm_num
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg (Real.rpow_nonneg (eventMean_nonneg s hp hd) _) (Real.rpow_nonneg (eventPrior_nonneg s hp) _))
        (mul_pos (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos (positive_prior sᶜ hc) _))
  have h := renyi_binary_moment hα s hp hd hprior hdensity
  have hlog := (Real.log_le_log_iff hpositive (hpositive.trans_le h)).mpr h
  exact div_le_div_of_nonneg_right hlog (sub_nonneg.mpr hα.le)

end NPOracle.Occupancy
