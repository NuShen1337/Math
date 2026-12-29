import Statement.Foundations.FiniteTestSteps.IntegerBlockCode
import Theoretical.Foundations.FiniteTestSteps.GaussianCompare
import Theoretical.Foundations.FiniteTestSteps.GaussianPair
import Theoretical.Foundations.Oracle.OracleLoop

/-! # Using a varying-order matrix on other computable inputs -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {δ : A → ℕ} {M N : ∀ a, IntBlock (δ a)}

theorem Readable.comp {f : B → A} (hm : Readable M) (hf : Run Zero f) :
    Readable (fun a => M (f a)) := by
  obtain ⟨g,hg,he⟩ := hm
  exact ⟨_,hg.comp ((hf.comp Run.fst).pair Run.snd),fun _ _ _ => he _ _ _⟩

theorem Readable.ext (hm : Readable M) (he : ∀ a, M a = N a) :
    Readable N := by
  rwa [← funext he]

theorem Readable.adjoint (hm : Readable M) : Readable (fun a => (M a)ᴴ) := by
  obtain ⟨g,hg,he⟩ := hm
  refine ⟨_,integer_star (hg.comp (Run.fst.pair (Run.snd.right.pair Run.snd.left))),?_⟩
  exact fun a i j => congrArg star (he a j i)

end BoundaryDomains.FiniteTest
