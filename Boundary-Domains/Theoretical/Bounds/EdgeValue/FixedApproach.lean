import Statement.Bounds.EdgeValue.MarketData

/-! # A fixed exponential supporting line survives a bounded-fee limit -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence Panels Real
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}
  {u v z c h a : ℝ}

theorem bounded_lines {c : ℕ → ℝ} (ht : Tendsto c atTop (𝓝 0)) (hx : 0 ≤ x)
    (hy : ∀ u : ℝ, 0 ≤ u → ∀ i, (1+u)*x ≤ y + Real.exp u*c i) : x = 0 := by
  have h (u : ℝ) (hu : 0 ≤ u) : (1+u)*x ≤ y := by
    have he : Tendsto (fun i => y + Real.exp u*c i) atTop (𝓝 (y+Real.exp u*0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul ht)
    rw [mul_zero,add_zero] at he
    exact ge_of_tendsto he (Eventually.of_forall (hy u hu))
  by_contra hn
  have hv := h (|y|/x) (div_nonneg (abs_nonneg _) hx)
  rw [add_mul,one_mul,div_mul_cancel₀ _ hn] at hv
  linarith [lt_of_le_of_ne hx (Ne.symm hn),le_abs_self y]

theorem vanishing_fractions (c : ℕ → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hu : ∀ i, c i ≤ 1/((i:ℝ)+1)) : Tendsto c atTop (𝓝 0) := by
  exact squeeze_zero hc hu tendsto_one_div_add_atTop_nhds_zero_nat

end BoundaryDomains.Bounds.Capacity
