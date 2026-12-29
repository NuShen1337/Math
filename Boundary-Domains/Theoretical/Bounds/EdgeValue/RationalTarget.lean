import Statement.Bounds.EdgeValue.MarketData

/-! # Positive ratios and the scale factor in the price formula -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence Panels Real
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}
  {u v z c h a : ℝ}

theorem positive_ratio (hx : 0 ≤ x) (hy : x < y) :
    ∃ b k : ℕ, 0 < b ∧ 0 < k ∧ x < (k:ℝ)/b ∧ (k:ℝ)/b < y := by
  obtain ⟨q,hq,hu⟩ := exists_rat_btwn hy
  have hb := q.den_pos
  have hp : (0 : ℝ) < q.num := by
    have he := hx.trans_lt hq
    rw [Rat.cast_def] at he
    simpa only [zero_mul] using (lt_div_iff₀ (show 0 < (q.den:ℝ) by positivity)).mp he
  have hn : 0 < q.num := by exact_mod_cast hp
  have hr : (q.num.toNat : ℝ)/q.den = q := by
    rw [Rat.cast_def]
    congr 1
    exact_mod_cast (show (q.num.toNat : ℤ) = q.num by omega)
  exact ⟨q.den,q.num.toNat,hb,by omega,hr.symm ▸ hq,hr.symm ▸ hu⟩

theorem scaled_target [Fintype V] (F : Coeff) (G : V → V → Prop)
    (hb : 0 < b) (hk : 0 < k) (t : ℕ) :
    (k:ℝ)/b * (t+2 : ℝ) * benchmark F G b k t = max 0 ((k:ℝ)/b-strict F G) := by
  have hK : 0 < (k:ℝ)/b := by positivity
  rw [benchmark,mul_assoc,mul_div_cancel₀ _ (show (t+2 : ℝ) ≠ 0 by positivity),
    mul_max_of_nonneg _ _ hK.le,mul_zero,mul_sub,mul_one,mul_div_cancel₀ _ hK.ne']

end BoundaryDomains.Bounds.Capacity
