import Theoretical.Foundations.FiniteTestSteps.StoredSteps
import Statement.Foundations.FiniteTestRational.RatTableData

/-! # Effective checking of all conditions on one numerator matrix -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {δ : A → ℕ} {M N : ∀ a, IntBlock (δ a)}

theorem signs_run {b : A → ℕ} (real : Bool) (hm : Readable M) (hd : Run Zero δ)
    (hb : Run Zero b) : Computes Zero (fun a => IntegralSigns real (b a) (M a)) := by
  have hr : Computes Zero (fun _ : A => real = true) := by
    cases real with
    | false => exact Computes.reject.ext fun _ => by simp
    | true => exact Computes.reject.not.ext fun _ => by simp
  exact (hm.adjoint.equal hm hd).and (((hm.mul hm hd).equal
    (hm.scale (integer_nat hb)) hd).and (hr.imp (hm.real hd)))

theorem edge_run {b p q : A → ℕ} (hm : Readable M) (hn : Readable N) (hd : Run Zero δ)
    (hb : Run Zero b) (hp : Run Zero p) (hq : Run Zero q) :
    Computes Zero (fun a => integerTest ((q a:GaussianInt) • (M a*N a)) (p a*b a*b a)) :=
  integer_test_run ((hm.mul hn hd).scale (integer_nat hq)) hd ((hp.nmul hb).nmul hb)

end BoundaryDomains.FiniteTest
