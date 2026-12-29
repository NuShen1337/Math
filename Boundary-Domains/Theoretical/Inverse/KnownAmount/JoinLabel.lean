import Statement.Inverse.KnownAmount.PairOutput
import Theoretical.Inverse.NumberedMinimum.PairingWords
import Statement.Foundations.Clipping.UnionData

/-! # Relabeling the joined graph preserves every score supremum -/

namespace BoundaryDomains.CodeGraph

open Counter Program SimpleGraph

theorem branch_value (A B : Diagram) (m : ℕ) (F : Coeff) (d : ℕ) (z : ℝ) :
    optimum F (A.onBranch B m).G.Adj d z =
      optimum F (graphJoin (A.G ⊕g B.G) (Clip.isolated m)).Adj d z :=
  relabel_value (graphIso (paidUnion A B m) (paidNumber A B m)) F d z

end BoundaryDomains.CodeGraph
