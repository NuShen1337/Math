import Theoretical.Bounds.EdgeValue.FixedApproach

/-! # The sign of the infimum at one positive capacity -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence Panels Real
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}
  {u v z c h a : ℝ}

theorem benchmark_nonneg [Fintype V] (F : Coeff) (G : V → V → Prop) (b k t : ℕ) :
    0 ≤ benchmark F G b k t := by
  exact div_nonneg (le_max_left _ _) (by positivity)

theorem benchmark_zero [Fintype V] (F : Coeff) (G : V → V → Prop)
    (hb : 0 < b) (hk : 0 < k) (t : ℕ) :
    benchmark F G b k t = 0 ↔ (k : ℝ)/b ≤ strict F G := by
  have hh : 0 < (k : ℝ)/b := by positivity
  rw [benchmark,div_eq_zero_iff]
  have hn : (t+2 : ℝ) ≠ 0 := by positivity
  rw [or_iff_left hn, max_eq_left_iff, sub_nonpos, one_le_div hh]

end BoundaryDomains.Bounds.Capacity
