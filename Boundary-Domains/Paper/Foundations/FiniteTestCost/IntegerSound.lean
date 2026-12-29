import Theoretical.Foundations.FiniteTestCost.SignedOutput
import Theoretical.Foundations.FiniteTestRational.VerifiedInteger

/-! # The measured program accepts precisely the supplied witnesses -/

noncomputable section
namespace BoundaryDomains.FiniteVerify

open Matrix Effective Finset FiniteTest
variable {A B : Type}
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem program_iff (real : Bool) (E : Fin n → Fin n → Prop)
    (b p q : ℕ) (t : ℚ) (U : Fin n → IntBlock d) (hd : 0 < d) (hb : 0 < b) (hq : 0 < q) :
    (verify real E b p q t U).result = true ↔
      Fits (subfield real) E ((p:ℝ)/q) (rationalTable b U) ∧
        (t:ℝ) ≤ score (rationalTable b U) :=
  (value_verify real E b p q t U).trans (verified_iff U hd hb hq)

end BoundaryDomains.FiniteVerify
