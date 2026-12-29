import Theoretical.Inverse.Transfer.Semantics

/-! # The scalar action in the rank quotient and its evaluation on representatives -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

def scalars (D : Tower) : ℂ →+* D.Space := D.reduce.comp (algebraMap ℂ D.Rows)

theorem reduce_eval (D : Tower) (X : I → D.Rows) (f : Expr I) :
    D.reduce (fun i => eval (fun v => X v i) f) =
      ringValue (scalars D) (fun v => D.reduce (X v)) f := by
  induction f with
  | var i => rfl
  | const q =>
    rw [ringValue,scalars,RingHom.comp_apply,Algebra.algebraMap_eq_smul_one]
    rfl
  | add f g hf hg =>
    rw [ringValue,← hf,← hg,← map_add]
    rfl
  | mul f g hf hg =>
    rw [ringValue,← hf,← hg,← map_mul]
    rfl
  | adj f hf =>
    rw [ringValue,← hf,reduce_star]
    rfl

end BoundaryDomains.RankRing
