import Theoretical.Inverse.TraceGate.CompareLarge

/-! # Division by the physical order and the number of slots -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem lower_scalar (hk : 0 < k) (hd : 0 < d) (he : l*d ≤ k*(a+b)+m) :
    (l:ℝ)/k - ((m:ℝ)/d)/k - (b:ℝ)/d ≤ (a:ℝ)/d := by
  field_simp
  linarith [show (l:ℝ)*d ≤ k*((a:ℝ)+b)+m by exact_mod_cast he]

theorem upper_scalar (hk : 0 < k) (hd : 0 < d) (he : k*a ≤ u*d+m+k*b) :
    (a:ℝ)/d ≤ (u:ℝ)/k + ((m:ℝ)/d)/k + (b:ℝ)/d := by
  field_simp
  linarith [show (k:ℝ)*a ≤ u*(d:ℝ)+m+k*(b:ℝ) by exact_mod_cast he]

end BoundaryDomains.RankRing
