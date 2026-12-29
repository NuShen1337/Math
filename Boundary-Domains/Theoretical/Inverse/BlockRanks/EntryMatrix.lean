import Theoretical.Inverse.BlockRanks.FiniteRows

/-! # A single entry as a matrix between two coordinate summands -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

variable [DecidableEq I] [DecidableEq J]

theorem entry_matrix (i : I) (j : J) (A : Square d) (s : I × Fin d) (t : J × Fin d) :
    (axis d i * A * (axis d j)ᴴ) s t = if s.1=i then
      (if t.1=j then A s.2 t.2 else 0) else 0 := by
  obtain ⟨s,r⟩ := s
  obtain ⟨t,c⟩ := t
  by_cases hi : s=i <;> by_cases hj : t=j <;>
    simp [axis,Matrix.mul_apply,hi,hj,one_apply]

theorem rebuild [Fintype I] [Fintype J] (A : Grid I J d) :
    flat A = ∑ i, ∑ j, axis d i * A i j * (axis d j)ᴴ := by
  ext s t
  simp only [Matrix.sum_apply,entry_matrix]
  simp [flat,Matrix.comp_apply]

end BoundaryDomains.RankRing
