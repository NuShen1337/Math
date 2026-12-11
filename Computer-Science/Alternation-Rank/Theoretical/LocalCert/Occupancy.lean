import Theoretical.LocalCert.OccupancyModel
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace NPOracle

namespace Occupancy

variable {Ω Q : Type} [Fintype Ω]

theorem hit_mass_le_occupation {q : Nat} (trace : Ω → Fin q → Option Q) (bad : Q → Prop)
    (prior : Ω → ℝ) (hp : ∀ x, 0 ≤ prior x) :
    mean prior (indicator (fun x => ∃ i z, trace x i = some z ∧ bad z)) ≤
    mean prior (hitCount trace bad) := by
  classical
  unfold mean
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (hp x)
  unfold hitCount
  by_cases h : ∃ i z, trace x i = some z ∧ bad z
  · obtain ⟨i, z, hz, hb⟩ := h
    simpa [indicator, show ∃ i z, trace x i = some z ∧ bad z from ⟨i, z, hz, hb⟩,
      show ∃ z, trace x i = some z ∧ bad z from ⟨z, hz, hb⟩] using
      Finset.single_le_sum (f := fun i => indicator (fun x => ∃ z, trace x i = some z ∧ bad z) x)
        (fun _ _ => by unfold indicator; split <;> norm_num) (Finset.mem_univ i)
  · rw [indicator, ite_eq_right h]
    exact Finset.sum_nonneg (fun _ _ => by unfold indicator; split <;> norm_num)

theorem occupation_sum {q : Nat} (trace : Ω → Fin q → Option Q) (bad : Q → Prop) (prior : Ω → ℝ) :
    mean prior (hitCount trace bad) =
      ∑ i, mean prior (indicator (fun x => ∃ z, trace x i = some z ∧ bad z)) := by
  simp only [mean, hitCount, Finset.mul_sum]
  exact Finset.sum_comm

private theorem weighted_cauchy (prior h g : Ω → ℝ) (hp : ∀ x, 0 ≤ prior x) :
    (mean prior (fun x => h x * g x)) ^ 2 ≤
      mean prior (fun x => h x ^ 2) * mean prior (fun x => g x ^ 2) := by
  let u (x : Ω) := Real.sqrt (prior x) * h x
  let v (x : Ω) := Real.sqrt (prior x) * g x
  have hm (x : Ω) : u x * v x = prior x * (h x * g x) := by
    change √(prior x) * h x * (√(prior x) * g x) = _
    rw [show √(prior x) * h x * (√(prior x) * g x) =
        (√(prior x)) ^ 2 * (h x * g x) by ring, Real.sq_sqrt (hp x)]
  have hu (x : Ω) : u x ^ 2 = prior x * h x ^ 2 := by simp [u, mul_pow, Real.sq_sqrt (hp x)]
  have hv (x : Ω) : v x ^ 2 = prior x * g x ^ 2 := by simp [v, mul_pow, Real.sq_sqrt (hp x)]
  simpa only [mean, hm, hu, hv, mul_comm] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

private theorem centered_second_moment (prior density : Ω → ℝ)
    (htotal : (∑ x, prior x) = 1) (hmean : mean prior density = 1) :
    mean prior (fun x => (density x - 1) ^ 2) = secondMoment prior density - 1 := by
  unfold mean at hmean
  unfold secondMoment mean
  have hpoint (x : Ω) : prior x * (density x - 1) ^ 2 =
      prior x * density x ^ 2 - (prior x * density x) * 2 + prior x := by ring
  simp only [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hmean, htotal]
  ring

/-- Centered second-moment transport for an arbitrary real-valued
observation. For a soft error in [0,1], the variance is at most beta(1-beta). -/
theorem centered_density_transport (prior density e : Ω → ℝ) (hp : ∀ x, 0 ≤ prior x)
    (htotal : (∑ x, prior x) = 1) (hmean : mean prior density = 1) :
    mean prior (fun x => density x * e x) ≤
      mean prior e + Real.sqrt ((secondMoment prior density - 1) * variance prior e) := by
  let β := mean prior e
  have hm : mean prior (fun x => (density x - 1) * (e x - β)) =
      mean prior (fun x => density x * e x) - β := by
    unfold mean at hmean ⊢
    simp only [mul_sub, sub_mul, mul_one, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← mul_assoc, hmean, htotal]
    change _ - β - (1 * β - 1 * β) = _
    ring
  have hc := weighted_cauchy prior (fun x => density x - 1) (fun x => e x - β) hp
  rw [hm, centered_second_moment prior density htotal hmean] at hc
  change (mean prior (fun x => density x * e x) - β) ^ 2 ≤ _ * variance prior e at hc
  have hpos : 0 ≤ (secondMoment prior density - 1) * variance prior e :=
    (sq_nonneg _).trans hc
  have hs : mean prior (fun x => density x * e x) - β ≤
      Real.sqrt ((secondMoment prior density - 1) * variance prior e) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rwa [Real.sq_sqrt hpos]
  linarith only [hs]

theorem bounded_variance (prior e : Ω → ℝ) (hp : ∀ x, 0 ≤ prior x)
    (htotal : (∑ x, prior x) = 1) (he : ∀ x, 0 ≤ e x ∧ e x ≤ 1) :
    variance prior e ≤ mean prior e * (1 - mean prior e) := by
  let β := mean prior e
  have hvar : variance prior e = mean prior (fun x => e x ^ 2) - β ^ 2 := by
    unfold variance
    change (∑ x, prior x * (e x - β) ^ 2) = _ - _
    have hpoint (x : Ω) : prior x * (e x - β) ^ 2 =
        prior x * e x ^ 2 - (prior x * e x) * (2 * β) + prior x * β ^ 2 := by ring
    simp only [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, htotal]
    change _ - β * (2 * β) + 1 * β ^ 2 = (∑ x, prior x * e x ^ 2) - _
    ring
  rw [hvar]
  have hb : mean prior (fun x => e x ^ 2) ≤ β := by
    apply Finset.sum_le_sum
    intro x _
    have h := mul_le_mul_of_nonneg_left (he x).2 (he x).1
    exact mul_le_mul_of_nonneg_left (by simpa [pow_two] using h) (hp x)
  nlinarith only [hb]

theorem bounded_density_transport (prior density e : Ω → ℝ) (hp : ∀ x, 0 ≤ prior x)
    (htotal : (∑ x, prior x) = 1) (hmean : mean prior density = 1)
    (he : ∀ x, 0 ≤ e x ∧ e x ≤ 1) :
    let β := mean prior e
    mean prior (fun x => density x * e x) ≤
      β + Real.sqrt ((secondMoment prior density - 1) * (β * (1 - β))) := by
  dsimp only
  apply (centered_density_transport prior density e hp htotal hmean).trans
  have hnonneg : 0 ≤ secondMoment prior density - 1 := by
    rw [← centered_second_moment prior density htotal hmean]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x) (sq_nonneg _)
  exact add_le_add (le_refl _)
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (bounded_variance prior e hp htotal he) hnonneg))

theorem sharp_event_density (prior : Ω → ℝ) (htotal : (∑ x, prior x) = 1)
    (event : Ω → Prop) (β v : ℝ) (hβ : mean prior (indicator event) = β)
    (hlo : 0 < β) (hhi : β < 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    ∃ density : Ω → ℝ, (∀ x, 0 ≤ density x) ∧ mean prior density = 1 ∧
      mean prior (fun x => density x * indicator event x) = v ∧
      secondMoment prior density = 1 + (v - β) ^ 2 / (β * (1 - β)) := by
  classical
  have hn : 0 < 1 - β := by linarith
  let density (x : Ω) := if event x then v / β else (1 - v) / (1 - β)
  have hsplit (r s : ℝ) : mean prior (fun x => if event x then r else s) =
      r * β + s * (1 - β) := by
    have hpoint (x : Ω) : prior x * (if event x then r else s) =
        r * (prior x * indicator event x) + s * (prior x - prior x * indicator event x) := by
      by_cases hx : event x <;> simp [indicator, hx] <;> ring
    change (∑ x, prior x * (if event x then r else s)) = _
    simp only [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, htotal]
    change r * mean prior (indicator event) + s * (1 - mean prior (indicator event)) = _
    rw [hβ]
  refine ⟨density, ?_, ?_, ?_, ?_⟩
  · intro x
    unfold density
    split
    · exact div_nonneg hv.1 hlo.le
    · exact div_nonneg (by linarith only [hv.2]) hn.le
  · unfold density
    rw [hsplit, div_mul_cancel₀ _ hlo.ne', div_mul_cancel₀ _ hn.ne']
    ring
  · have hpoint : (fun x => density x * indicator event x) =
        fun x => if event x then v / β else 0 := by
      funext x
      by_cases hx : event x <;> simp [density, indicator, hx]
    rw [hpoint, hsplit, div_mul_cancel₀ _ hlo.ne', zero_mul, add_zero]
  · have hpoint : (fun x => density x ^ 2) =
        fun x => if event x then (v / β) ^ 2 else ((1 - v) / (1 - β)) ^ 2 := by
      funext x
      by_cases hx : event x <;> simp [density, hx]
    rw [secondMoment, hpoint, hsplit]
    field_simp [hlo.ne', hn.ne']
    ring

end Occupancy

end NPOracle
