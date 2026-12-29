import Paper.Bounds.WorstCase.InstanceBounds

/-! # Taking the better of the two bounds, also at error zero -/

noncomputable section
namespace BoundaryDomains.Bounds.Worst

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W K : Type} [RCLike K] {n k p d m s Δ R : ℕ} {Φ ε : ℝ} {r : V → ℕ}

theorem two_scales {x c b : ℝ} (h : 0 ≤ ε)
    (h₁ : x ≤ c * Real.sqrt n) (h₂ : 0 < ε → x ≤ b * (1/ε))
    (hc : 0 ≤ c) (hb : 0 ≤ b) : x ≤ (c+b)*scale n ε := by
  unfold scale
  split
  · exact h₁.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) (by positivity))
  · next hn =>
      have hp := lt_of_le_of_ne h (Ne.symm hn)
      rcases min_choice (Real.sqrt n) (1/ε) with hl|hl <;> rw [hl]
      · exact h₁.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) (by positivity))
      · exact (h₂ hp).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc) (by positivity))

theorem square_scale (hm : m^2 ≤ n * (2*Δ+2)*R^2) :
    (m:ℝ) ≤ (2*Δ+2:ℝ)*R * Real.sqrt n := by
  have ha : (m:ℝ)^2 ≤ (n:ℝ) * (2*Δ+2:ℝ) * R^2 := by exact_mod_cast hm
  have hb : (2*Δ+2:ℝ) ≤ (2*Δ+2:ℝ)^2 := by nlinarith [(Nat.cast_nonneg (α := ℝ) Δ)]
  have ht : (m:ℝ)^2 ≤ ((2*Δ+2:ℝ)*R * Real.sqrt n)^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow]
    refine ha.trans ?_
    calc
      _ ≤ (n:ℝ) * (2*Δ+2:ℝ)^2 * R^2 := by gcongr
      _ = _ := by ring
  exact le_of_sq_le_sq ht (by positivity)

theorem gram_scale {A : Test V s Δ} {X : Frames K d r} [Fintype V]
    (h : (gramCost A X ε)^2 ≤ n * (2*Δ+2)*R^2)
    (hx : Ortho X) (hr : ∀ v, r v ≤ R) (hR : 1 ≤ R) (he : 0 ≤ ε) (he' : ε ≤ 1) :
    (gramCost A X ε:ℝ) ≤ gramConstant s Δ * R * scale n ε := by
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  have heq : gramConstant s Δ * (R:ℝ) =
      (2*Δ+2:ℝ)*R + ((2*s*(1+s*Δ):ℝ)+1)*R := by unfold gramConstant; ring
  rw [heq]
  apply two_scales he (square_scale h) _ (by positivity) (by positivity)
  intro he0
  have hi : (1:ℝ) ≤ 1/ε := (one_le_div he0).mpr he'
  have hb : (gramCost A X ε:ℝ) ≤ (s:ℝ)*R*(1+s*Δ)*(1+1/ε)+1 := by
    have hc := (Nat.cast_le (α := ℝ)).mpr (gram_budget A hx hr he0)
    refine hc.trans ?_
    push_cast
    exact (Nat.ceil_lt_add_one (by positivity)).le
  refine hb.trans ?_
  calc
    _ ≤ (s:ℝ)*R*(1+s*Δ)*(1/ε+1/ε)+R*(1/ε) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add_left hi _) (by positivity))
        (one_le_mul_of_one_le_of_one_le hR' hi)
    _ = _ := by ring

theorem metric_scale {A : Test V s Δ} {X : V → Block ℝ d 1} [Fintype V]
    (hx : Aspect X Φ) (hp : 0 < Φ) (he : 0 ≤ ε) (he' : ε ≤ 1) :
    (metricCost A X ε:ℝ) ≤ metricConstant s Δ Φ * scale (Fintype.card V) ε := by
  have h₁ : (metricCost A X ε:ℝ) ≤ (2*Δ+2:ℝ)*Real.sqrt (Fintype.card V) := by
    simpa using square_scale (R := 1) (n := Fintype.card V) (Δ := Δ)
      (show (metricCost A X ε)^2 ≤ Fintype.card V * (2*Δ+2)*1^2 by simpa using metric_exact A X he)
  have heq : metricConstant s Δ Φ = (2*Δ+2:ℝ) + ((s:ℝ)*(1+s*Δ)*(1+4*Φ^2)+s*Δ+2) := by
    unfold metricConstant
    ring
  rw [heq]
  apply two_scales he h₁ _ (by positivity) (by positivity)
  intro he0
  have hi : (1:ℝ) ≤ 1/ε := (one_le_div he0).mpr he'
  have hb : (metricCost A X ε:ℝ) ≤ (s:ℝ)*(1+s*Δ)*(1+4*Φ^2/ε)+1+(s*Δ+1) := by
    have hc := (Nat.cast_le (α := ℝ)).mpr (metric_budget A hx hp he0)
    refine hc.trans ?_
    unfold radialBudget
    push_cast
    exact add_le_add_left (Nat.ceil_lt_add_one (by positivity)).le _
  refine hb.trans ?_
  calc
    _ ≤ (s:ℝ)*(1+s*Δ)*(1/ε+4*Φ^2/ε)+1/ε+(s*Δ+1)*(1/ε) := by
      exact add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left (add_le_add_left hi _) (by positivity)) hi)
        (le_mul_of_one_le_right (by positivity) hi)
    _ = _ := by ring

end BoundaryDomains.Bounds.Worst
