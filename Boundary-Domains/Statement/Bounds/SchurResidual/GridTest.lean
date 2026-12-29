import Statement.Bounds.SchurResidual.IntegerInput
import Statement.Bounds.TriangularGrid.IntegerTrial

/-! # A second exact verifier on the same triangular digit enumeration -/

namespace BoundaryDomains.Bounds.Schur

open Matrix FiniteTest Finset
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator
variable {W : Type} {d b p q D B : ℕ}

def digits (c : TriangleGrid.Digits W d b) (w : W) : IntegerArray d :=
  Matrix.of fun i j => ((c w s(i,j)).val:ℤ) - b

variable [Fintype W] [DecidableEq W] (E : W → W → Prop) [DecidableRel E]

def gridCheck (p q : ℕ) (c : TriangleGrid.Digits W d b) : Bool :=
  let U := TriangleGrid.matrices c
  @decide ((∀ x, IntegralSigns true b (U x)) ∧
    (∀ x y, E x y → edgeCheck b p q (U x) (U y) = true) ∧
      0 ≤ ∑ x, (((U x).trace.re : ℤ) : ℚ)) (by
        unfold IntegralSigns
        infer_instance)

def gridReward (p q : ℕ) (r : TriangleGrid.Trial W D B) : ℚ :=
  if gridCheck E p q r.2.2 then TriangleGrid.amount r.2.2 else 0

def gridSearch (p q D B : ℕ) : ℚ :=
  (insert 0 ((univ : Finset (TriangleGrid.Trial W D B)).image
    (gridReward E p q))).max' (insert_nonempty _ _)

end BoundaryDomains.Bounds.Schur
