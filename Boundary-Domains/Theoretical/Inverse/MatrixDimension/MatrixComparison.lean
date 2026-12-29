import Theoretical.Inverse.MatrixDimension.MatrixRange
import Theoretical.Inverse.Allocation.IsometricPair
import Theoretical.Inverse.Balance.Trim

/-! # Comparison in a fixed physical order -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}

open Matrix
open scoped Matrix

theorem matrix_comparison (hd : 0 < d) (P Q : Square d)
    (hp : IsStarProjection P) (hq : IsStarProjection Q)
    (h : matrixTr d P ≤ matrixTr d Q) :
    ∃ U, star U*U=P ∧ Q*U=U := by
  rw [matrix_tr hp,matrix_tr hq,div_le_div_iff_of_pos_right (by positivity : (0:ℝ)<d)] at h
  obtain ⟨A,ha,he,ht⟩ := Compiler.take_rank (matrix_proj.mp hq) (show P.rank ≤ Q.rank by
    exact_mod_cast h)
  obtain ⟨U,hu,_,_,hv⟩ := Minimum.equivalent_ranges (matrix_proj.mp hp) ha ht.symm
  exact ⟨U,hu,nest he hv⟩

end BoundaryDomains.Free
