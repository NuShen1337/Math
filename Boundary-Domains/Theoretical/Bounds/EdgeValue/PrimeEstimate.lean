import Theoretical.Bounds.EdgeValue.PrimeFraction

/-! # Valuation bounds the negative logarithm with no additive constant -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence Panels Real
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}
  {u v z c h a : ℝ}

theorem numerator_size (hp : p.Prime) (hn : 0 < n) :
    (padicValNat p n : ℝ) * Real.log p ≤ Real.log n := by
  have h : (p:ℝ)^(padicValNat p n) ≤ n := by
    exact_mod_cast Nat.le_of_dvd hn pow_padicValNat_dvd
  have hh := hp.pos
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) h

theorem prime_charge (hp : p.Prime) (hn : 0 < n) (k d : ℕ) :
    -Real.log ((n:ℝ)/p^k) / d ≤ charge p d ((n:ℚ)/p^k) := by
  have hh := hp.pos
  unfold charge
  rw [prime_value hp hn,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,
    Real.log_div (by positivity) (by positivity),Real.log_pow,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.log_natCast_nonneg _))
  linarith [numerator_size hp hn]

end BoundaryDomains.Bounds.Capacity
