import Theoretical.Inverse.RateClock.CellDepth

/-! # Endpoints and recursion on the selected spectral sites -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {A B : Square d} {V J W : Type}

theorem Descent.steps {y : ℕ → ℝ} (hy : Descent m d k c t y) (hm : 1 < m)
    (hd : 0 < d) (hk : 0 < k) (hc : c ≤ 1/2) :
    Steps (Nat.log m d) k c t (fun j => y (m^(Nat.log m d-j)-1)) := by
  have hp : 0 < m := by omega
  refine ⟨fun _ => hy.interval _,?_,?_,?_⟩
  · have hlt : d < m^(Nat.log m d+1) := Nat.lt_pow_succ_log_self hm d
    have hs := hy.high (m^(Nat.log m d+1)-1) (by omega)
    rwa [cell_parent hp] at hs
  · have hs := (abs_le.mp (hy.low 0 hd)).2
    rw [Nat.zero_div] at hs
    have h₀ := hy.interval 0
    have h₁ := pow_le_of_le_one h₀.1 h₀.2 hk.ne'
    simp only [tsub_self,pow_zero]
    nlinarith [mul_le_mul_of_nonneg_right hc (pow_nonneg h₀.1 k)]
  · intro j hj
    have hs := (abs_le.mp (hy.low _ (cell_inside hm hd (Nat.sub_le (Nat.log m d) j)))).1
    rw [show Nat.log m d-j = Nat.log m d-(j+1)+1 by omega,cell_parent hp] at hs
    rw [show Nat.log m d-j = Nat.log m d-(j+1)+1 by omega]
    linarith

end BoundaryDomains.Rates
