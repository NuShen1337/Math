import Theoretical.Foundations.FiniteTestSteps.TableRun
import Theoretical.Foundations.FiniteTestRational.VerifiedInteger

/-! # The encoded procedure verifies precisely the supplied normalized table -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem input_verifier (real : Bool) :
    Computes Zero (inspect real) ∧
      ∀ (T : Graph) (d b p q r s : ℕ) (t : ℚ), 0 < d → 0 < b → 0 < q →
        let P := rationalTable b (arrayAt T.n d b r s)
        (inspect real ((T,d,p,q,t),b,r,s) ↔
          Fits (subfield real) T.G.Adj ((p:ℝ)/q) P ∧ (t:ℝ) ≤ score P) :=
  ⟨inspect_run real,fun _ _ _ _ _ _ _ _ hd hb hq => verified_iff _ hd hb hq⟩

end BoundaryDomains.FiniteTest
