import Statement.Inverse.Timetable.PricingData
import Theoretical.Inverse.Timetable.Exponential
import Theoretical.Inverse.Discount.DiscountSum

/-! # The discount absorbs the worst rank loss of a step -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B X Y Z U P : R} {S : Subring R}
  {a b c s x y z r : ℝ} {t n k l : ℕ}

theorem factor_ratio (k : ℕ) : ratio (factor k)=(radix k:ℝ)⁻¹ := by
  unfold ratio factor radix
  push_cast
  rw [one_div,inv_pow,mul_inv_rev,div_eq_mul_inv]

theorem factor_ok (hk : (64:ℝ) ≤ k) :
    0 < (factor k:ℝ) ∧ (factor k:ℝ)<1 ∧ ratio (factor k)*k ≤ 1/2 := by
  rw [factor_ratio,radix,factor]
  push_cast
  refine ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith),?_⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  nlinarith

theorem radix_bound (k : ℕ) : 2 ≤ radix k := by
  unfold radix
  exact Nat.le_mul_of_pos_right _ (by positivity)

variable [Fintype Q] [Fintype K] [Fintype V] [DecidableEq Q] [DecidableEq K]

theorem price_ok (C : Machine Q K) (a : Q × Bool → Op V) :
    0 < (unitPrice C a:ℝ) ∧ (unitPrice C a:ℝ)<1 ∧ ratio (unitPrice C a)*speed C a ≤ 1/2 :=
  factor_ok (speed_le C a)

end BoundaryDomains.Controller
