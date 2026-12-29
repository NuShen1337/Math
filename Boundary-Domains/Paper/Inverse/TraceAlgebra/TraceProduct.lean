import Paper.Inverse.TraceAlgebra.TraceIdeal

/-! # Involution and rational polynomial evaluation in the tracial quotient -/

noncomputable section
namespace BoundaryDomains.Tracial

open Filter Topology Matrix Program
open scoped Matrix.Norms.L2Operator
variable {V J : Type*} {ω : Filter ℕ}

theorem polynomial_image (ω : Filter ℕ) (X : V → SeqMat) (f : Expr V) :
    polynomial (fun v => quotient ω (X v)) f = quotient ω (evaluate X f) := by
  induction f with
  | var => rfl
  | const q => exact ((quotient ω).commutes _).symm
  | add f g hf hg => rw [polynomial,hf,hg,← map_add]; rfl
  | mul f g hf hg => rw [polynomial,hf,hg,← map_mul]; rfl
  | adj f hf => rw [polynomial,hf,quotient_star]; rfl

theorem evaluate_at (X : V → SeqMat) (f : Expr V) (n : ℕ) :
    (evaluate X f).val n = Program.eval (fun v => (X v).val n) f := by
  induction f with
  | var => rfl
  | const q => rw [evaluate,Algebra.algebraMap_eq_smul_one]; rfl
  | add f g hf hg =>
    rw [Program.eval,← hf,← hg]
    rfl
  | mul f g hf hg =>
    rw [Program.eval,← hf,← hg]
    rfl
  | adj f hf =>
    rw [Program.eval,← hf]
    rfl

end BoundaryDomains.Tracial
