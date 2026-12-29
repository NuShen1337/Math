import Statement.Inverse.Obstruction.GateOps

/-! # Evaluation of a finitely indexed sum in any enumeration -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem addList_eval (T : Table I d) (f : J → Expr I) (s : List J) (hs : s.Nodup) :
    eval T (addList f s) = ∑ j ∈ s.toFinset, eval T (f j) := by
  induction s with
  | nil => simp [addList,eval]
  | cons j s ih =>
    rw [List.nodup_cons] at hs
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using hs.1),← ih hs.2]
    rfl

theorem addFamily_eval [Fintype J] (T : Table I d) (f : J → Expr I) :
    eval T (addFamily f) = ∑ j, eval T (f j) := by
  rw [addFamily,addList_eval _ _ _ (nodup_toList _),toList_toFinset]

end BoundaryDomains.RankRing
