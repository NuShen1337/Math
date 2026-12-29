import Theoretical.Foundations.FiniteTestSteps.GridContents
import Theoretical.Foundations.FiniteTestSteps.ReadableEqual

/-! # Choosing and maintaining a finite sequence of matrix entries -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {δ : A → ℕ} {M N : ∀ a, IntBlock (δ a)}

theorem Readable.code (hm : Readable M) (hd : Run Zero δ) :
    ∃ f : A → ℕ, Run Zero f ∧ ∀ a, stored (δ a) (f a) = M a := by
  have hy : Run Zero (@Prod.snd A ℕ) := Run.snd
  have ht := stored_read (hd.comp Run.fst) hy
  exact (ht.equal (hm.comp Run.fst) (hd.comp Run.fst)).select fun a => stored_all (M a)

end BoundaryDomains.FiniteTest
