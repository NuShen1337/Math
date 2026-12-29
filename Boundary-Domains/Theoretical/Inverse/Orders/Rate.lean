import Theoretical.Inverse.Clocks.Clock

/-! # A finite crossing estimate and the length of the scalar clock -/

namespace BoundaryDomains.Clock

variable {γ C b t u x y : ℝ}

/-- A capped potential avoids assumptions about monotonicity of the noisy
trajectory. Above 4u it cannot cross 2u in a single step. -/
theorem capped_step (hg : 1 < γ) (hc : 0 ≤ C) (hc' : C ≤ 1/4)
    (ht : 0 ≤ t) (htu : t ≤ u) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hstep : x - C*x^γ - t ≤ y) :
    min (2*u) x - min (2*u) y ≤ C*(4*u)^γ + t := by
  have hu := ht.trans htu
  have hnon : 0 ≤ C*(4*u)^γ + t := by positivity
  by_cases h : x ≤ 4*u
  · have hp := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx h (by linarith : 0 ≤ γ)) hc
    have hm := min_le_right (2*u) x
    rcases le_total (2*u) y with hy|hy
    · rw [min_eq_left hy]
      linarith [min_le_left (2*u) x]
    · rw [min_eq_right hy]
      linarith
  · have hpow : x^γ ≤ x := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' hx hx' zero_le_one hg.le
    have hsmall := mul_le_mul hc' hpow (Real.rpow_nonneg hx _) (by norm_num)
    rw [min_eq_left (by linarith : 2*u ≤ y)]
    linarith [min_le_left (2*u) x]

theorem crossing (r : ℕ → ℝ) (N : ℕ) (hg : 1 < γ) (hc : 0 ≤ C) (hc' : C ≤ 1/4)
    (ht : 0 ≤ t) (htu : t ≤ u) (h0 : 2*u ≤ r 0) (hend : r N ≤ u)
    (hx : ∀ j < N, 0 ≤ r j ∧ r j ≤ 1)
    (hs : ∀ j < N, r j - C*(r j)^γ - t ≤ r (j+1)) :
    u ≤ (N : ℝ) * (C*(4*u)^γ + t) := by
  have hi : ∀ j ≤ N, min (2*u) (r 0) - min (2*u) (r j) ≤ (j : ℝ) * (C*(4*u)^γ + t) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have h := capped_step hg hc hc' ht htu (hx j hj).1 (hx j hj).2 (hs j hj)
      rw [Nat.cast_succ]
      linarith [ih (by omega)]
  have h := hi N le_rfl
  rw [min_eq_left h0,min_eq_right (by linarith : r N ≤ 2*u)] at h
  linarith

/-- With t = b u^γ the cost of a crossing is at least a constant times
u^(1-γ), hence a constant times t^(-(γ-1)/γ). -/
theorem crossing_power (r : ℕ → ℝ) (N : ℕ) (hg : 1 < γ) (hc : 0 ≤ C) (hc' : C ≤ 1/4)
    (hb : 0 < b) (hu : 0 < u) (htu : b*u^γ ≤ u) (h0 : 2*u ≤ r 0) (hend : r N ≤ u)
    (hx : ∀ j < N, 0 ≤ r j ∧ r j ≤ 1)
    (hs : ∀ j < N, r j - C*(r j)^γ - b*u^γ ≤ r (j+1)) :
    u^(1-γ) / (C*4^γ + b) ≤ (N : ℝ) := by
  have h := crossing r N hg hc hc' (by positivity) htu h0 hend hx hs
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hu.le] at h
  rw [Real.rpow_sub hu,Real.rpow_one, div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  linarith

theorem no_strict_crossing (r : ℕ → ℝ) (N : ℕ) (hg : 1 < γ) (hc : 0 ≤ C) (hc' : C ≤ 1/4)
    (h0 : 0 < r 0) (hx : ∀ j < N, r j ≤ 1)
    (hs : ∀ j < N, r j - C*(r j)^γ ≤ r (j+1)) : 0 < r N := by
  suffices h : ∀ j ≤ N, 0 < r j from h N le_rfl
  intro j
  induction j with
  | zero => exact fun _ => h0
  | succ j ih =>
    intro hj
    have hp := ih (by omega)
    have hu : (r j)^γ ≤ r j := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hp (hx j hj) hg.le
    have hs' := mul_le_mul_of_nonneg_left hu hc
    nlinarith [hs j hj]

/-- A mean-value estimate for the reciprocal power gives an explicit
upper bound on the number of dyadic layers needed for a given height. -/
theorem power_step (hg : 1 < γ) (hb : 0 < b) (hy : 0 < y)
    (h : b*x^γ ≤ x-y) (hx : 0 < x) :
    x^(1-γ) + (γ-1)*b ≤ y^(1-γ) := by
  have hxy : y < x := by linarith [show 0 < b*x^γ by positivity]
  have deriv (z : ℝ) (hz : 0 < z) :
      HasDerivAt (fun w : ℝ => w^(1-γ)) ((1-γ)*z^(-γ)) z := by
    simpa only [show 1-γ-1 = -γ by ring] using
      (Real.hasDerivAt_rpow_const (p := 1-γ) (Or.inl hz.ne'))
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (fun w : ℝ => w^(1-γ))
    (fun z : ℝ => (1-γ)*z^(-γ)) hxy
    (fun z hz => (deriv z (hy.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun z hz => deriv z (hy.trans hz.1))
  have hsp := hy.trans hs.1
  rw [eq_div_iff (by linarith : x-y ≠ 0), Real.rpow_neg hsp.le] at he
  have hsx := Real.rpow_le_rpow hsp.le hs.2.le (by linarith : 0 ≤ γ)
  have hlow : b ≤ (s^γ)⁻¹ * (x-y) := by
    rw [← div_eq_inv_mul,le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hsx hb.le).trans h
  linarith [mul_le_mul_of_nonneg_left hlow (by linarith : 0 ≤ γ-1)]

theorem power_progress (ρ : ℕ → ℝ) (hg : 1 < γ) (hb : 0 < b) (h0 : ρ 0 = 1)
    (hp : ∀ i, 0 < ρ i) (h : ∀ i, b*(ρ i)^γ ≤ ρ i-ρ (i+1)) (n : ℕ) :
    1 + n*((γ-1)*b) ≤ (ρ n)^(1-γ) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [Nat.cast_succ]
    linarith [power_step hg hb (hp (n+1)) (h n) (hp n)]

end BoundaryDomains.Clock
