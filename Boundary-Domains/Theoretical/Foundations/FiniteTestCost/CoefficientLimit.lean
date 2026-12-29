import Theoretical.Foundations.FiniteTestCost.StageLimit

/-! # All coefficient tests fit the same polynomial and digit budget -/

noncomputable section
namespace BoundaryDomains.FiniteVerify

open Matrix Effective Finset FiniteTest
variable {A B : Type}
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {r u v : ℝ} {M N : IntBlock d} {a b c : ℕ} {x y : GaussianInt}

theorem coefficients_bound (hr : 2 ≤ r) (hd : (d:ℝ) ≤ r)
    (hm : Small M (r^10)) :
    Budget (coefficients M) (coefficientsCount d) (r^powerLimit d) := by
  unfold coefficients coefficientsCount allCount
  apply each_bound
  intro i
  obtain ⟨hc,hs⟩ := stage_bound hr hd hm i.isLt.le
  have hp := product_small hr hd hm hs
  refine (hc.widen (Nat.mul_le_mul_right _ i.isLt.le)
    (high hr (by unfold powerLimit;omega))).next ?_
  refine ((product_bound hr hd hm hs).grow hr (by unfold powerLimit;omega)).next ?_
  simp only [value_product]
  exact ((power_trace hr hd hp).grow hr (by unfold powerLimit;omega)).next (bit_bound _ _)

end BoundaryDomains.FiniteVerify
