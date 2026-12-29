import Theoretical.Foundations.FiniteTestSteps.Accessible
import Theoretical.Foundations.FiniteTestSteps.ComplexSum
import Theoretical.Foundations.FiniteTestSteps.GaussianProduct

/-! # Computable matrix multiplication and trace -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {δ : A → ℕ} {M N : ∀ a, IntBlock (δ a)}

theorem Readable.mul (hm : Readable M) (hn : Readable N) (hd : Run Zero δ) :
    Readable (fun a => M a * N a) := by
  obtain ⟨f,hf,he⟩ := hm
  obtain ⟨g,hg,hu⟩ := hn
  have ha : Run Zero (fun p : (A × ℕ × ℕ) × ℕ => p.1.1) := Run.fst.left
  have hx := hf.comp (ha.pair (Run.fst.right.left.pair Run.snd))
  have hy := hg.comp (ha.pair (Run.snd.pair Run.fst.right.right))
  refine ⟨_,integer_sum (integer_mul hx hy) (hd.comp Run.fst),fun a i j => ?_⟩
  rw [← Fin.sum_univ_eq_sum_range]
  change _ = ∑ k, M a i k * N a k j
  exact sum_congr rfl fun k _ => congrArg₂ (· * ·) (he a i k) (hu a k j)

theorem Readable.trace (hm : Readable M) (hd : Run Zero δ) :
    Run Zero (fun a => (M a).trace) := by
  obtain ⟨f,hf,he⟩ := hm
  have hx := hf.comp (Run.fst.pair (Run.snd.pair Run.snd))
  refine (integer_sum hx hd).ext fun a => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => he a i i

end BoundaryDomains.FiniteTest
