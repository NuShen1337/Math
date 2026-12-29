import Theoretical.Foundations.FiniteTestCost.TotalOutput

/-! # Exact Boolean output of the complete integral program -/

noncomputable section
namespace BoundaryDomains.FiniteVerify

open Matrix Effective Finset FiniteTest
variable {A B : Type}
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem value_edges (E : Fin n → Fin n → Prop) (b p q : ℕ) (U : Fin n → IntBlock d) :
    (verifyAll fun i j => if E i j then edge b p q (U i) (U j) else bit true).result = true ↔
      ∀ i j, E i j → integerTest ((q:GaussianInt) • (U i * U j)) (p*b*b) := by
  rw [verify_value]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  by_cases h : E i j
  · rw [ite_eq_left h,imp_iff_right h,value_edge]
  · simp [h,bit]

theorem value_verify (real : Bool) (E : Fin n → Fin n → Prop)
    (b p q : ℕ) (t : ℚ) (U : Fin n → IntBlock d) :
    (verify real E b p q t U).result = true ↔ verified real E b p q t U := by
  simp only [verify,both_value,value_score,value_edges,each_value,value_vertex,verified]

end BoundaryDomains.FiniteVerify
