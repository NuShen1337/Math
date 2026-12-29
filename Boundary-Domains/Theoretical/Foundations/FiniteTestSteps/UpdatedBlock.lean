import Theoretical.Foundations.FiniteTestSteps.ReadableBlock
import Theoretical.Foundations.FiniteTestSteps.ReadableProduct
import Theoretical.Foundations.FiniteTestSteps.ReadableScale

/-! # Producing the next numerator matrix from a saved state -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {δ : A → ℕ} {M N : ∀ a, IntBlock (δ a)}

theorem update_read (hm : Readable M) (hd : Run Zero δ) :
    ∃ g : A × ℕ × ℕ → ℕ, Run Zero g ∧ ∀ a k c,
      let P := M a * stored (δ a) c
      stored (δ a) (g (a,k,c)) =
        P.trace • (1 : IntBlock (δ a)) - ((k+1:ℕ) : GaussianInt) • P := by
  have ha : Run Zero (@Prod.fst A (ℕ × ℕ)) := Run.fst
  have hk : Run Zero (fun p : A × ℕ × ℕ => p.2.1) := Run.snd.left
  have hc : Run Zero (fun p : A × ℕ × ℕ => p.2.2) := Run.snd.right
  have hn := hd.comp ha
  have hp := (hm.comp ha).mul (stored_read hn hc) hn
  have hi := (identity_read (fun p : A × ℕ × ℕ => δ p.1)).scale (hp.trace hn)
  have ht := hp.scale (integer_nat hk.succ)
  obtain ⟨g,hg,he⟩ := (hi.sub ht).code hn
  exact ⟨g,hg,fun a k c => he (a,k,c)⟩

end BoundaryDomains.FiniteTest
