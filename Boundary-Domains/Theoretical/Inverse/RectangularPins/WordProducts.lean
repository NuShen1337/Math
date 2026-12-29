import Statement.Inverse.RectangularPins.WitnessMatrix

/-! # Evaluating a finite contraction of rational matrix words -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Filter Topology Finset Program Tracial
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R V : Type} {d k l u : ℕ}

variable [Ring R] [StarRing R] [Algebra ℂ R]

theorem word_sum (X : V → R) (f : J → Expr V) (s : List J) (hs : s.Nodup) :
    ringValue (algebraMap ℂ R) X (addList f s) =
      ∑ j ∈ s.toFinset, ringValue (algebraMap ℂ R) X (f j) := by
  induction s with
  | nil => simp [addList,ringValue]
  | cons j s ih =>
    rw [List.nodup_cons] at hs
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using hs.1),← ih hs.2]
    rfl

theorem word_product [Fintype J] (X : V → R)
    (A : Matrix I J (Expr V)) (B : Matrix J K (Expr V)) :
    (polyProd A B).map (ringValue (algebraMap ℂ R) X) =
      A.map (ringValue (algebraMap ℂ R) X) * B.map (ringValue (algebraMap ℂ R) X) := by
  ext i j
  rw [polyProd,Matrix.map_apply,Matrix.of_apply,addFamily,word_sum _ _ _ (nodup_toList _),
    toList_toFinset,Matrix.mul_apply]
  rfl

end BoundaryDomains.RankRing
