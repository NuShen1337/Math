import Theoretical.Bounds.TriangularGrid.IntegerAccepted

/-! # The trace quotient computed in rational arithmetic equals the projection score -/

noncomputable section
namespace BoundaryDomains.Bounds.TriangleGrid

open Matrix FiniteTest Finset
open scoped Matrix Matrix.Norms.L2Operator

variable {V : Type} {d b p q D B : ℕ}


variable [Fintype V] {E : V → V → Prop} [DecidableRel E]

theorem amount_eq (c : Digits V d b) (hq : 0 < q) (hd : 0 < d) (hb : 0 < b)
    (ha : accept E p q c = true) :
    (amount c : ℝ) = score (rationalTable b (matrices c)) := by
  have hf := (accept_iff _ hq hd hb).mp ha
  unfold amount score totalRank
  push_cast
  have he (v : V) := integer_trace (matrices c v) hb (hf.proj v)
  simp only [he,← Finset.mul_sum,rationalTable]
  field_simp

end BoundaryDomains.Bounds.TriangleGrid
