import Statement.Inverse.RectangularPins.WitnessMatrix

/-! # Evaluating adjoints, differences and identity matrices entry by entry -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Filter Topology Finset Program Tracial
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R V : Type} {d k l u : ℕ}

variable [Ring R] [StarRing R] [Algebra ℂ R]

theorem word_sub (X : V → R) (A B : Matrix I J (Expr V)) :
    (polySub A B).map (ringValue (algebraMap ℂ R) X) =
      A.map (ringValue (algebraMap ℂ R) X) - B.map (ringValue (algebraMap ℂ R) X) := by
  ext i j
  simp [polySub,RankRing.difference,ringValue,sub_eq_add_neg]

theorem word_adjoint (X : V → R) (A : Matrix I J (Expr V)) :
    (polyAdj A).map (ringValue (algebraMap ℂ R) X) =
      (A.map (ringValue (algebraMap ℂ R) X))ᴴ := by
  rfl

theorem word_one (X : V → R) (I : Type) [DecidableEq I] :
    (polyOne V I).map (ringValue (algebraMap ℂ R) X) = 1 := by
  ext i j
  by_cases h : i=j <;> simp [polyOne,h,ringValue,Matrix.one_apply]

theorem word_copies (X : V → R) (k : ℕ) (A : Matrix I J (Expr V)) :
    (polyCopies k A).map (ringValue (algebraMap ℂ R) X) =
      copies k (A.map (ringValue (algebraMap ℂ R) X)) := by
  ext i j
  by_cases h : i.2=j.2 <;> simp [polyCopies,h,copies,blockDiagonal_apply,ringValue]

end BoundaryDomains.RankRing
