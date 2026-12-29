import Statement.Inverse.FreeFrame.StackData
import Theoretical.Inverse.Division.DivisionEval

/-! # The two rational halves of one block gate -/

noncomputable section
namespace BoundaryDomains.Column

open Matrix Program
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {b d : ℕ} {Y : Table (Fin b) d} {P Q : Square d}

variable {X : Table (Bool ⊕ V) d}

theorem eval_first (X : Table (Bool ⊕ V) d) :
    eval X (first V) = halfSum (X (.inl false)) (X (.inl true)) := by
  simp [first,eval,halfSum]

theorem eval_rest (X : Table (Bool ⊕ V) d) :
    eval X (rest V) = halfDiff (X (.inl false)) (X (.inl true)) := by
  simp [rest,eval,halfDiff,difference,sub_eq_add_neg]

theorem eval_zero (X : Table (Bool ⊕ V) d) (p : Fin b → Expr V) :
    eval X (extend p 0) = halfSum (X (.inl false)) (X (.inl true)) := by
  simpa [extend] using eval_first X

theorem eval_succ (X : Table (Bool ⊕ V) d) (p : Fin b → Expr V) (i : Fin b) :
    eval X (extend p i.succ) =
      eval (X ∘ Sum.inr) (p i) * halfDiff (X (.inl false)) (X (.inl true)) := by
  simp [extend,eval,eval_rest,eval_rename]

theorem parts (hp : P ∈ unitary (Square d)) (hq : Q ∈ unitary (Square d)) :
    (halfSum P Q)ᴴ * halfSum P Q + (halfDiff P Q)ᴴ * halfDiff P Q = 1 := by
  have he : (P+Q)ᴴ * (P+Q) + (P-Q)ᴴ * (P-Q) = (4:ℂ) • (1 : Square d) := by
    rw [conjTranspose_add,conjTranspose_sub,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,
      Matrix.mul_add,Matrix.mul_sub,Matrix.mul_sub,show Pᴴ*P = 1 from hp.1,show Qᴴ*Q = 1 from hq.1]
    rw [show (4:ℂ) = 1+1+1+1 by norm_num]
    simp only [add_smul,one_smul]
    abel
  simp only [halfSum,halfDiff,conjTranspose_smul,star_div₀,star_one,star_ofNat,
    Matrix.smul_mul,Matrix.mul_smul,← smul_add,he,smul_smul]
  norm_num

end BoundaryDomains.Column
