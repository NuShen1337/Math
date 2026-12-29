import Statement.Bounds.Geometry.TestData

/-! # One singular support shift with the direction scaled to top eigenvalue one -/

noncomputable section
namespace BoundaryDomains.Bounds.Reduction

open Matrix Module Unitary
open scoped Matrix ComplexOrder MatrixOrder Classical

variable {K : Type} [RCLike K] {d q : ℕ} {A B : selfAdjoint (Block K d d)}

def supportStep (A B : selfAdjoint (Block K d d)) : Prop :=
  ∃ (F : Block K d A.val.rank) (H : Block K A.val.rank A.val.rank) (hh : H.IsHermitian),
    A.val = F*Fᴴ ∧ F.rank = A.val.rank ∧ H ≠ 0 ∧
    IsGreatest (Set.range hh.eigenvalues) 1 ∧
    (1-H).PosSemidef ∧ (1-H).rank < A.val.rank ∧ B.val = F*(1-H)*Fᴴ

end BoundaryDomains.Bounds.Reduction
