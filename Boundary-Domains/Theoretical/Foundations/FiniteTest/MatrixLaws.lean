import Theoretical.Foundations.FiniteTest.ZeroLaws

/-! # Interpreting polynomial pairs as complex matrix entries -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (x : Assignment) (a b : Parts) (d : ℕ) (A B : ArrayExpr)

theorem prod_value : join (prod a b) x = join a x * join b x := by
  apply Complex.ext <;> simp [join,prod,Term.evaluate,Term.neg,sub_eq_add_neg]

theorem sum_value : join (sum a b) x = join a x + join b x := by rfl

theorem conj_value : join (conj a) x = star (join a x) := by
  apply Complex.ext <;> simp [join,conj,neg_value]

theorem csum_value (f : ℕ → Parts) :
    join (csum d f) x = ∑ i : Fin d, join (f i.val) x := by
  apply Complex.ext <;> simp [join,csum,num_value,Complex.re_sum,Complex.im_sum]

theorem plus_value : mat x d (plus A B) = mat x d A + mat x d B := by
  ext i j
  exact sum_value _ _ _

theorem adj_value : mat x d (adj A) = (mat x d A)ᴴ := by
  ext i j
  exact conj_value _ _

theorem times_eval : mat x d (times d A B) = mat x d A * mat x d B := by
  ext i j
  simp only [times,mat,of_apply,csum_value,prod_value,mul_apply]

theorem target_value (z : ℚ) :
    mat x d (target z) = algebraMap ℝ (Square d) ((z:ℝ)^2) := by
  rw [Algebra.algebraMap_eq_smul_one]
  ext i j
  by_cases h : i=j
  · subst j
    simp [mat,target,join,sq_value,Term.evaluate,Complex.real_smul]
    exact (Complex.ofReal_pow _ _).trans (by rw [Complex.ofReal_ratCast])
  · simp [mat,target,join,Term.evaluate,h,Fin.ext_iff.not.mp h]
    rfl

end BoundaryDomains.FiniteTest
