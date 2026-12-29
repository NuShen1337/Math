import Theoretical.Inverse.NumberField.RationalRoot

/-! # Rational polynomial functional calculus in the original field -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix Polynomial Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder ComplexConjugate Classical

variable {F : Coeff} {d k m n : ℕ} {A B C M N T U V : Square d}

theorem entries_eval (hm : Entries F M) (p : ℚ[X]) : Entries F (aeval M p) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C,Algebra.algebraMap_eq_smul_one]
    have he := (Entries.one (α := Fin d) F).smul (F.rational_scalar a)
    simpa only [Rat.cast_smul_eq_qsmul] using he
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n a h =>
    rw [pow_succ,← mul_assoc,map_mul,aeval_X]
    exact h.mul hm

theorem hermitian_eval (hm : M.IsHermitian) (p : ℚ[X]) : (aeval M p).IsHermitian := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C,Matrix.algebraMap_eq_diagonal]
    apply Matrix.isHermitian_diagonal_of_self_adjoint
    apply _root_.funext
    intro i
    change star ((algebraMap ℚ ℂ) a) = algebraMap ℚ ℂ a
    simp
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n a h =>
    rw [pow_succ,← mul_assoc,map_mul,aeval_X]
    rw [IsHermitian,conjTranspose_mul,hm.eq,h.eq]
    have he := congrArg (aeval M) (mul_comm (X : ℚ[X]) (Polynomial.C a*X^n))
    simpa only [map_mul,aeval_X] using he

theorem diagonal_eval (v : Fin d → ℝ) (p : ℚ[X]) :
    aeval (diagonal (fun i => (v i:ℂ))) p =
      diagonal (fun i => (aeval (v i) p : ℂ)) := by
  induction p using Polynomial.induction_on with
  | C a =>
    simp only [aeval_C,Matrix.algebraMap_eq_diagonal,diagonal_eq_diagonal_iff]
    intro i
    change algebraMap ℚ ℂ a = _
    simp
  | add p q hp hq =>
    simp only [map_add,hp,hq,diagonal_add,Complex.ofReal_add]
  | monomial n a h =>
    simp only [pow_succ,← mul_assoc,map_mul,aeval_X] at *
    rw [h]
    simp [diagonal_mul_diagonal]

end BoundaryDomains.Factor
