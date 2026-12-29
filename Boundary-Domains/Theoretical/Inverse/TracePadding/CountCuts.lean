import Statement.Inverse.TracePadding.SpectralTotal

/-! # At nonnegative thresholds the cuts count strict singular values -/

noncomputable section
namespace BoundaryDomains.Program

open Finset Filter Topology Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {V : Type*} {d k m n : ℕ} {F : Coeff}
variable {A : Square d} {B : Square m} {Y : Square n}

theorem total_higher (A : Square d) {t : ℝ} (ht : 0 ≤ t) :
    singularTotal A (aboveAt t) = badCount A t := by
  rw [singularTotal,badCount]
  simp only [aboveAt,Real.lt_sqrt ht]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem total_negative (A : Square d) {t : ℝ} (ht : t < 0) :
    singularTotal A (aboveAt t) = d := by
  unfold singularTotal aboveAt
  have he (i : Fin d) := ht.trans_le (Real.sqrt_nonneg (squaredValues A i))
  simp [he]

theorem padded_higher (he : d*k + m=n)
    (hc : ∀ t, 0 ≤ t → badCount Y t = badCount A t * k + badCount B t) (t : ℝ) :
    singularTotal Y (aboveAt t) =
      singularTotal A (aboveAt t)*k + singularTotal B (aboveAt t) := by
  rcases le_or_gt 0 t with h|h
  · rw [total_higher _ h,total_higher _ h,total_higher _ h,hc _ h]
    push_cast
    rfl
  rw [total_negative _ h,total_negative _ h,total_negative _ h]
  exact_mod_cast he.symm

end BoundaryDomains.Program
