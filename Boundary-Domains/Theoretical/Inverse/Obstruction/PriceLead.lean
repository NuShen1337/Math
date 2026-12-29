import Theoretical.Inverse.Obstruction.ListCharge
import Theoretical.Inverse.Programs.ProgramPrice

/-! # Changing from integer quotas to normalized cost -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem coverage_ratio [Fintype I] (q : I → ℕ) (hk : 0 < k) (hd : 0 < d)
    (h : (∑ v, q v)*d + k*a ≤ k*(b+l)) :
    (∑ v, (q v:ℝ)/k) - (l:ℝ)/d ≤ (b:ℝ)/d - (a:ℝ)/d := by
  have he : (∑ v, (q v:ℝ)) * d + k*(a:ℝ) ≤ k*((b:ℝ)+l) := by exact_mod_cast h
  rw [← Finset.sum_div]
  have hk' : (0:ℝ) < k := by positivity
  have hd' : (0:ℝ) < d := by positivity
  field_simp
  linarith

end BoundaryDomains.RankRing
