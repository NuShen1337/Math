import Theoretical.Inverse.Discount.DiscountSum
import Theoretical.Inverse.Discount.DiscountError

/-! # Passing from a finite prefix to the full series -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

open Filter Topology

variable {u E : ℕ → ℝ}

theorem limit_charge (hs : 0 < s) (ht : s < 1) (hr : 0 ≤ r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : ratio s*b ≤ 1/2)
    (hu : UnitStream u) (hp : ∀ i, 0 ≤ E i)
    (h : ∀ t, 1-u t+s^2*E (t+1) ≤ 2*E t + a*b^t*r) :
    debit s u ≤ E 0 + a*r := by
  apply le_of_tendsto' (hu.compl.sums hs ht).tendsto_sum_nat
  intro n
  have h₁ := limited_geometric (mul_nonneg (ratio_nonneg s) hb) hg n
  linarith only [telescope h n,mul_nonneg (pow_nonneg (ratio_nonneg s) n) (hp n),
    mul_le_mul_of_nonneg_right h₁ (mul_nonneg ha hr)]

end BoundaryDomains.Controller
