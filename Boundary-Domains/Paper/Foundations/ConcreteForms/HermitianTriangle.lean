import Theoretical.Foundations.ConcreteForms.NormalCoordinates
import Theoretical.Foundations.RankObstruction.MetricTriangle

/-! # The three central traces with the Hermitian matrices of Section 17 -/

noncomputable section
namespace BoundaryDomains.Forms

open RankCost Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {d : ℕ} {A B C : Sq d}

theorem hermitian_triangle [NeZero d] (ha : A.PosDef) (hb : B.PosDef) (hc : C.PosDef) :
    (frobeniusSquare (relativeTangent A B) + frobeniusSquare (relativeTangent B C) +
      frobeniusSquare (relativeTangent A C)) / 23040 ≤
      (relativeTangent A B * relativeTangent A C).trace.re +
      (relativeTangent B C * relativeTangent B A).trace.re +
      (relativeTangent C A * relativeTangent C B).trace.re := by
  rw [(tangent_trace ha hb).2,(tangent_trace hb hc).2,(tangent_trace ha hc).2,energy_comm A C,
    tangent_cross ha,tangent_cross hb,tangent_cross hc]
  exact triangle ha hb hc

end BoundaryDomains.Forms
