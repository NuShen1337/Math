import Theoretical.Foundations.FiniteTestCost.CoefficientOutput
import Statement.Foundations.FiniteTestCost.InputTrace

/-! # Vertex projection and edge tests in the measured program -/

noncomputable section
namespace BoundaryDomains.FiniteVerify

open Matrix Effective Finset FiniteTest
variable {A B : Type}
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem value_vertex (real : Bool) (b : ℕ) (M : IntBlock d) :
    (vertex real b M).result = true ↔ IntegralSigns real b M := by
  simp only [vertex,Trace.next,value_transpose,value_product,value_scale,
    both_value,same_value,verify_value,bit,decide_eq_true_eq,IntegralSigns]
  exact and_congr Iff.rfl (and_congr Iff.rfl
    ⟨fun h hr i j => h i j hr,fun h i j hr => h hr i j⟩)

theorem value_edge (b p q : ℕ) (M N : IntBlock d) :
    (edge b p q M N).result = true ↔ integerTest ((q:GaussianInt) • (M*N)) (p*b*b) := by
  simp only [edge,Trace.next,value_product,value_scale,store]
  have he : (p:GaussianInt)*b*b = ((p*b*b:ℕ):GaussianInt) := by push_cast; rfl
  rw [he,value_normGate]

end BoundaryDomains.FiniteVerify
