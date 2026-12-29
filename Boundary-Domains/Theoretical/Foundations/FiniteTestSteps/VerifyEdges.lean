import Theoretical.Foundations.FiniteTestSteps.CodedBlocks
import Theoretical.Foundations.FiniteTestSteps.BlockConditions
import Theoretical.Foundations.EffectiveGraphs.GraphRun

/-! # A bounded check of the Gram residual for every edge -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem edge_conditions (x : Supplied) :
    (∀ v < x.1.1.n, ∀ w < x.1.1.n, x.1.1.edge v w →
      integerTest ((x.1.2.2.2.1:GaussianInt) • (numerator x v * numerator x w))
        (x.1.2.2.1*x.2.1*x.2.1)) ↔
      ∀ v w : Fin x.1.1.n, x.1.1.G.Adj v w →
        integerTest ((x.1.2.2.2.1:GaussianInt) • (numerator x v * numerator x w))
          (x.1.2.2.1*x.2.1*x.2.1) := by
  constructor
  · exact fun h v w e => h _ v.isLt _ w.isLt ((Graph.at_fin (U := x.1.1) v w).mpr e)
  · exact fun h v hv w hw e => h ⟨v,hv⟩ ⟨w,hw⟩ ((Graph.edges (U := x.1.1) hv hw).mp e)

theorem check_edges :
    Computes Zero (fun x : Supplied =>
      ∀ v w : Fin x.1.1.n, x.1.1.G.Adj v w →
        integerTest ((x.1.2.2.2.1:GaussianInt) • (numerator x v * numerator x w))
          (x.1.2.2.1*x.2.1*x.2.1)) := by
  have hx : Run Zero (fun p : (Supplied × ℕ) × ℕ => p.1.1) := Run.fst.left
  have hv : Run Zero (fun p : (Supplied × ℕ) × ℕ => p.1.2) := Run.fst.right
  have hw : Run Zero (@Prod.snd (Supplied × ℕ) ℕ) := Run.snd
  have hn := hx.left.right
  have hq := edge_run (numerator_read hx hv) (numerator_read hx hw) hn.left
    hx.right.left hn.right.left hn.right.right.left
  have he := (hx.left.left.edge hv hw).imp hq
  exact ((he.all_lt Run.fst.left.left.order).all_lt Run.id.left.left.order).ext edge_conditions

end BoundaryDomains.FiniteTest
