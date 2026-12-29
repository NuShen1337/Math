import Theoretical.Foundations.FiniteTestCost.VectorTrace
import Statement.Foundations.FiniteTestCost.MatrixTrace

/-! # Cost and acceptance of finite conjunctions -/

noncomputable section
namespace BoundaryDomains.FiniteVerify

open Matrix Effective Finset FiniteTest
variable {A B : Type}
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {a b : ℕ} {u : ℝ}

theorem each_bound {f : Fin n → Trace Bool} (h : ∀ i, Budget (f i) a u) :
    Budget (each n f) (n*a+(n+1)) u :=
  (wires_bound h).next (count_andAll _ _)

theorem verify_bound {f : Fin d → Fin d → Trace Bool} (h : ∀ i j, Budget (f i j) a u) :
    Budget (verifyAll f) (d*(d*a+(d+1))+(d+1)) u :=
  each_bound fun i => each_bound (h i)

theorem both_value (p q : Trace Bool) :
    (both p q).result = true ↔ p.result = true ∧ q.result = true := by
  exact Iff.of_eq (Bool.and_eq_true _ _)

theorem each_value (f : Fin n → Trace Bool) :
    (each n f).result = true ↔ ∀ i, (f i).result = true :=
  value_andAll _

theorem verify_value (f : Fin d → Fin d → Trace Bool) :
    (verifyAll f).result = true ↔ ∀ i j, (f i j).result = true :=
  (each_value _).trans (forall_congr' fun _ => each_value _)

end BoundaryDomains.FiniteVerify
