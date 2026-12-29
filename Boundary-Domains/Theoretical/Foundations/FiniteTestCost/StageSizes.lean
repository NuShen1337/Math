import Theoretical.Foundations.FiniteTestCost.EntrySize
import Theoretical.Foundations.FiniteTestCost.StageOutput

/-! # A single trace iteration increases the exponent by at most a plus three -/

noncomputable section
namespace BoundaryDomains.FiniteVerify

open Matrix Effective Finset FiniteTest
variable {A B : Type}
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {r u v : ℝ} {M N : IntBlock d} {a b c : ℕ} {x y : GaussianInt}

theorem step_bound (hr : 2 ≤ r) (hd : (d:ℝ) ≤ r) (hk : k < d)
    (hm : Small M (r^a)) (hn : Small N (r^b)) :
    Budget (step M k N) (updateCount d) (r^(a+b+3)) ∧
      Small (step M k N).result (r^(a+b+3)) := by
  have hp := product_small hr hd hm hn
  have ht := trace_small hr hd hp
  have hw : ‖(((k+1:ℕ):GaussianInt):ℂ)‖ ≤ r^1 := by
    rw [cast_size,pow_one]
    exact (Nat.cast_le.mpr hk).trans hd
  have hl := scale_small ht (power_identity r d)
  have hq := (scale_small hw hp).pow_raise hr (show 1+(a+b+1) ≤ a+b+2 by omega)
  constructor
  · unfold step updateCount
    refine ((product_bound hr hd hm hn).grow hr (by omega)).next ?_
    simp only [value_product]
    refine ((power_trace hr hd hp).grow hr (by omega)).next ?_
    simp only [value_total]
    refine ((power_scale ht (power_identity r d)).grow hr (by omega)).next ?_
    refine ((power_scale hw hp).grow hr (by omega)).next ?_
    simp only [value_scale]
    exact power_subtract hr hl hq
  · rw [value_step]
    exact power_difference hr hl hq

end BoundaryDomains.FiniteVerify
