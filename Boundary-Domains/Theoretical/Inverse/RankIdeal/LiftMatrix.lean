import Theoretical.Inverse.RankIdeal.BlockInvariant

/-! # Rank on matrices with entries in the quotient -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

variable {D : Tower}

def Tower.rk (D : Tower) [Fintype J] (A : Matrix I J D.Space) : ℝ :=
  limUnder (D.ω : Filter D.index) (count (D := D) (A.map Quotient.out))

theorem lift_matrix (D : Tower) (A : Matrix I J D.Space) :
    ∃ X : Matrix I J D.Rows, X.map D.reduce = A := by
  exact ⟨A.map Quotient.out,Matrix.ext fun i j => reduce_out D (A i j)⟩

theorem rk_image [Fintype I] [Fintype J] (A : Matrix I J D.Rows) :
    D.rk (A.map D.reduce) = limUnder (D.ω : Filter D.index) (count A) := by
  exact count_invariant (Matrix.ext fun i j => reduce_out D (D.reduce (A i j)))

theorem rk_limit [Fintype I] [Fintype J] (A : Matrix I J D.Rows) :
    Tendsto (count A) (D.ω : Filter D.index) (𝓝 (D.rk (A.map D.reduce))) := by
  rw [rk_image]
  exact count_limit A

theorem reduce_matrix_star (D : Tower) (A : Matrix I J D.Rows) :
    Aᴴ.map D.reduce = (A.map D.reduce)ᴴ := by
  ext i j
  exact (reduce_star D (A j i)).symm

end BoundaryDomains.RankRing
