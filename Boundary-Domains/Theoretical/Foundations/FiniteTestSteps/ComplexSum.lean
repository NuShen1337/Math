import Theoretical.Foundations.FiniteTestSteps.GaussianPair
import Theoretical.Foundations.Oracle.OracleLoop

/-! # Finite Gaussian integer accumulation -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem integer_sum {f : A × ℕ → GaussianInt} {n : A → ℕ} (hf : Run Zero f) (hn : Run Zero n) :
    Run Zero (fun a => ∑ j ∈ range (n a), f (a,j)) := by
  have hx : Run Zero (fun p : A × ℕ × GaussianInt => p.2.2) := Run.snd.right
  exact Run.loop (T := fun a k => ∑ j ∈ range k, f (a,j)) hn
    ((Run.const 0).ext (fun _ => by simp))
    (integer_add hx (hf.comp (Run.fst.pair Run.snd.left))) fun a k => sum_range_succ _ _

end BoundaryDomains.FiniteTest
