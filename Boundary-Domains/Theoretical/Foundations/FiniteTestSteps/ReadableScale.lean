import Theoretical.Foundations.FiniteTestSteps.Accessible
import Theoretical.Foundations.FiniteTestSteps.GaussianProduct

/-! # Pointwise operations and the identity matrix -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {δ : A → ℕ} {M N : ∀ a, IntBlock (δ a)}

theorem Readable.sub (hm : Readable M) (hn : Readable N) : Readable (fun a => M a - N a) := by
  obtain ⟨f,hf,he⟩ := hm
  obtain ⟨g,hg,hu⟩ := hn
  exact ⟨_,integer_sub hf hg,fun a i j => congrArg₂ (· - ·) (he a i j) (hu a i j)⟩

theorem Readable.scale {z : A → GaussianInt} (hm : Readable M) (hz : Run Zero z) :
    Readable (fun a => z a • M a) := by
  obtain ⟨f,hf,he⟩ := hm
  exact ⟨_,integer_mul (hz.comp Run.fst) hf,fun a i j => congrArg (z a * ·) (he a i j)⟩

theorem identity_read (δ : A → ℕ) : Readable (fun a => (1 : IntBlock (δ a))) := by
  have hi : Run Zero (fun p : A × ℕ × ℕ => p.2.1) := Run.snd.left
  have hj : Run Zero (fun p : A × ℕ × ℕ => p.2.2) := Run.snd.right
  refine ⟨_,(hi.neqNat hj).ite (Run.const 1) (Run.const 0),fun a i j => ?_⟩
  simp [Matrix.one_apply,Fin.ext_iff]

end BoundaryDomains.FiniteTest
