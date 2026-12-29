import Theoretical.Foundations.FiniteTestCost.StageOutput

/-! # Every returned sign agrees with its trace coefficient -/

noncomputable section
namespace BoundaryDomains.FiniteVerify

open Matrix Effective Finset FiniteTest
variable {A B : Type}
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem value_coefficients (M : IntBlock d) :
    (coefficients M).result = true ↔ ∀ k < d, 0 ≤ (traceTest M k).re := by
  rw [coefficients,each_value]
  simp only [Trace.next,bit,value_stages,value_product,value_total,decide_eq_true_eq,
    traceTest,Fin.forall_iff]

theorem value_normGate (M : IntBlock d) (n : ℕ) :
    (normGate M (n:GaussianInt)).result = true ↔ integerTest M n := by
  simp only [normGate,Trace.next,store,value_scale,value_transpose,value_product,
    value_difference,value_coefficients,integerTest,FiniteTest.residual,pow_two]

end BoundaryDomains.FiniteVerify
