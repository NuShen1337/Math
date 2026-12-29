import Statement.Bounds.EdgeValue.MarketData

/-! # Pairing the two infima at one integral capacity -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V : Type} [Fintype V] {G : V → V → Prop} {F : Coeff}
  {b k n t p d : ℕ} {u v x : ℝ}


def endpointBill (F : Coeff) (G : V → V → Prop) (k p : ℕ) : Set (ℝ × ℝ) :=
  Set.range fun S : Schedule F G p =>
    (sInf (traceSet F G 1 k (S.pad 1 k) (S.length 1 k) p),
      (k:ℝ) * (S.length 1 k + 2 : ℝ) *
        sInf (amounts F G 1 k (S.pad 1 k) (S.length 1 k) p (S.rate 1 k) adjusted))

def endpointLoss (F : Coeff) (u v : ℝ) : ℝ :=
  match F with
  | .rational | .gaussian => u + v
  | .real | .complex => v

end BoundaryDomains.Bounds.Capacity
