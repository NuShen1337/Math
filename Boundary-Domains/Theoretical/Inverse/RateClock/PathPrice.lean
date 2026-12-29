import Theoretical.Inverse.RateClock.PathExtract
import Theoretical.Inverse.RateClock.RowsRead

/-! # Extracting a finite path without extra spectral assumptions -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {A B : Square d} {V J W : Type}

theorem price_steps (hh : 0 < h) (hk : 0 < k) (hr : 0 ≤ (r:ℝ)) (hr' : (r:ℝ) ≤ 1/2)
    (hd : 0 < d) (ht : 0 ≤ t) (hp : price F (ladder h k r) d t = 0) :
    ∃ y, Steps (Nat.log (radix h) d) k (r:ℝ) (error h t) y := by
  obtain ⟨X,hX,he⟩ := (no_charge _ ht hd).mp hp
  obtain ⟨y,hy⟩ := ladder_descent hr ht hX he
  exact ⟨_,hy.steps (radix_large hh) hd hk hr'⟩

end BoundaryDomains.Rates
