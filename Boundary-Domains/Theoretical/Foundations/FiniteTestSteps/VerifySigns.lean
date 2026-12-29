import Theoretical.Foundations.FiniteTestSteps.CodedBlocks
import Theoretical.Foundations.FiniteTestSteps.BlockConditions
import Theoretical.Foundations.EffectiveGraphs.GraphRun

/-! # A bounded check of all vertex equations -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem check_signs (real : Bool) :
    Computes Zero (fun x : Supplied =>
      ∀ v : Fin x.1.1.n, IntegralSigns real x.2.1 (numerator x v)) := by
  have hx : Run Zero (@Prod.fst Supplied ℕ) := Run.fst
  have hm := numerator_read hx Run.snd
  have hs := signs_run real hm hx.left.right.left hx.right.left
  refine (hs.all_lt Run.id.left.left.order).ext ?_
  exact fun _ => ⟨fun h v => h _ v.isLt,fun h i hi => h ⟨i,hi⟩⟩

end BoundaryDomains.FiniteTest
