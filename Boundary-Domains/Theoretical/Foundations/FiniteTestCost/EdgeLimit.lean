import Theoretical.Foundations.FiniteTestCost.NormLimit
import Statement.Foundations.FiniteTestCost.InputTrace

/-! # A polynomial bound for the check on one pair of vertices -/

noncomputable section
namespace BoundaryDomains.FiniteVerify

open Matrix Effective Finset FiniteTest
variable {A B : Type}
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {r u v : ℝ} {M N : IntBlock d} {a b c : ℕ} {x y : GaussianInt}

theorem nat_power {p : ℕ} (hp : (p:ℝ) ≤ r) : ‖((p:GaussianInt):ℂ)‖ ≤ r^1 := by
  rw [cast_size,pow_one]
  exact hp

theorem edge_bound {p q : ℕ} (hr : 2 ≤ r) (hd : (d:ℝ) ≤ r)
    (hb : (b:ℝ) ≤ r) (hp : (p:ℝ) ≤ r) (hq : (q:ℝ) ≤ r) (hm : Small M r) (hn : Small N r) :
    Budget (edge b p q M N) (windowCount d) (r^powerLimit d) := by
  have h := powerLimit_ge d
  have hs := product_small hr hd hm.pow_size hn.pow_size
  have h₁ := pow_mul_size (nat_power hp) (nat_power hb)
  have h₂ := pow_mul_size h₁ (nat_power hb)
  unfold edge windowCount
  refine ((product_bound hr hd hm.pow_size hn.pow_size).grow hr (by omega)).next ?_
  simp only [value_product]
  refine ((power_scale (nat_power hq) hs).grow hr (by omega)).next ?_
  refine ((store_bound h₁).grow hr (by omega)).next ?_
  refine ((store_bound h₂).grow hr (by omega)).next ?_
  simp only [value_scale,store]
  exact norm_bound hr hd (scale_small (nat_power hq) hs) h₂

end BoundaryDomains.FiniteVerify
