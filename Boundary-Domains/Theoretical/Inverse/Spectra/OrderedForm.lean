import Statement.Inverse.Construction.OrderedData
import Theoretical.Foundations.Costs.SupportCut

/-! # Diagonal calculus in a chosen frame -/

noncomputable section
namespace BoundaryDomains.Ordered

open Matrix Unitary
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d : ℕ} {A B P Q R : Square d} {U V : unitary (Square d)} {a b : Fin d → ℝ}

theorem values_mono (ha : A.IsHermitian) : Monotone (values ha) := by
  intro i j h
  apply ha.eigenvalues₀_antitone
  exact (show j.rev.val ≤ i.rev.val from Fin.rev_le_rev.mpr h)

theorem represent (ha : A.IsHermitian) : A = form ha.eigenvectorUnitary (values ha) := by
  refine ha.spectral_theorem.trans ?_
  unfold form
  congr 2
  funext i
  have he : values ha (index d i) = ha.eigenvalues i := by
    simp [values,index,Matrix.IsHermitian.eigenvalues]
  rw [he]
  rfl

theorem form_add (U : unitary (Square d)) (a b : Fin d → ℝ) :
    form U (fun i => a i + b i) = form U a + form U b := by
  simp only [form,Complex.ofReal_add,← map_add,diagonal_add]

theorem form_sub (U : unitary (Square d)) (a b : Fin d → ℝ) :
    form U (fun i => a i - b i) = form U a - form U b := by
  simp only [form,Complex.ofReal_sub,← map_sub,diagonal_sub]

theorem form_mul (U : unitary (Square d)) (a b : Fin d → ℝ) :
    form U (fun i => a i * b i) = form U a * form U b := by
  simp only [form,Complex.ofReal_mul,← map_mul,diagonal_mul_diagonal]

theorem form_pow (U : unitary (Square d)) (a : Fin d → ℝ) (n : ℕ) :
    form U (fun i => a i ^ n) = (form U a)^n := by
  simp only [form,Complex.ofReal_pow,← map_pow,diagonal_pow,Pi.pow_def]

theorem form_smul (U : unitary (Square d)) (c : ℝ) (a : Fin d → ℝ) :
    form U (fun i => c * a i) = (c:ℂ) • form U a := by
  simp only [form,Complex.ofReal_mul,← map_smul,← diagonal_smul]
  rfl

theorem form_zero (U : unitary (Square d)) : form U (fun _ => 0) = 0 := by
  simp [form]

theorem form_one (U : unitary (Square d)) : form U (fun _ => 1) = 1 := by
  simp [form]

theorem form_star (U : unitary (Square d)) (a : Fin d → ℝ) : (form U a)ᴴ = form U a := by
  unfold form
  rw [← star_eq_conjTranspose,← map_star,star_eq_conjTranspose,diagonal_conjTranspose]
  congr 2
  funext i
  simp

theorem form_trace (U : unitary (Square d)) (a : Fin d → ℝ) :
    (form U a).trace = ((∑ i, a i : ℝ) : ℂ) := by
  rw [form,conjStarAlgAut_apply,trace_mul_cycle,coe_star_mul_self,
    Matrix.one_mul,trace_diagonal,← Complex.ofReal_sum,Equiv.sum_comp]

theorem form_mono (U : unitary (Square d)) (h : ∀ i, a i ≤ b i) :
    form U a ≤ form U b := by
  apply star_right_conjugate_le_conjugate _ U.val
  rw [Matrix.le_iff,diagonal_sub,posSemidef_diagonal_iff]
  intro i
  exact sub_nonneg.mpr (by simp [Complex.le_def,h])

end BoundaryDomains.Ordered
