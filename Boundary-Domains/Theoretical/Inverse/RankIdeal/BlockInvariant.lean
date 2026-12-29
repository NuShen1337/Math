import Theoretical.Inverse.RankIdeal.BlockLimit
import Theoretical.Inverse.RankIdeal.RankStar

/-! # Representatives give the same limit exactly as required by the quotient -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

variable {D : Tower} [Fintype I] [Fintype J]

theorem count_order {A B : Matrix I J D.Rows}
    (h : A.map D.reduce = B.map D.reduce) :
    limUnder (D.ω : Filter D.index) (count A) ≤ limUnder (D.ω : Filter D.index) (count B) := by
  have hu : ∀ x y, D.null ((A-B) x y) :=
    fun x y => (reduce_eq D _ _).mp (congrArg (fun X => X x y) h)
  have he := (count_small _ hu).add (count_limit B)
  rw [zero_add] at he
  exact le_of_tendsto_of_tendsto' (count_limit A) he (count_diff A B)

theorem count_invariant {A B : Matrix I J D.Rows}
    (h : A.map D.reduce = B.map D.reduce) :
    limUnder (D.ω : Filter D.index) (count A) = limUnder (D.ω : Filter D.index) (count B) := by
  exact le_antisymm (count_order h) (count_order h.symm)

end BoundaryDomains.RankRing
