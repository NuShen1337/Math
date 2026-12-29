import Statement.Bounds.Binary.TreeData

/-! # A binary logarithmic comparison from the square-root inequality -/

noncomputable section
namespace BoundaryDomains.Bounds.Local

open Finset Real
open scoped Classical

variable {A : Type} [Fintype A] {a b : A} {x y : A → Bool} {S : Finset A}
variable {w p : (A → Bool) → ℝ} {N m k K Δ : ℕ} {u v t : ℝ}

theorem log_square (hu : 0 < u) (hv : 0 < v) :
    (Real.sqrt u-Real.sqrt v)^2 ≤ u*Real.log (u/v) - u + v := by
  have h := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt (v/u) by positivity)
  rw [Real.log_sqrt (by positivity),Real.log_div hv.ne' hu.ne',Real.sqrt_div hv.le] at h
  have hh := mul_le_mul_of_nonneg_left h hu.le
  have he : u*(Real.sqrt v/Real.sqrt u) = Real.sqrt u*Real.sqrt v := by
    rw [← mul_div_assoc,div_eq_iff (Real.sqrt_pos.mpr hu).ne']
    nlinarith [congrArg (fun t => t * Real.sqrt v) (Real.sq_sqrt hu.le)]
  rw [mul_sub,he] at hh
  rw [Real.log_div hu.ne' hv.ne']
  nlinarith [Real.sq_sqrt hu.le,Real.sq_sqrt hv.le]

theorem binary_log (hu : 0 < u) (hv : 0 < v) (hu' : u < 1) (hv' : v < 1) :
    ((2*u-1)-(2*v-1))^2 ≤ 16*(u*Real.log (u/v)+(1-u)*Real.log ((1-u)/(1-v))) := by
  have h := log_square hu hv
  have k := log_square (sub_pos.mpr hu') (sub_pos.mpr hv')
  have hh : (Real.sqrt u+Real.sqrt v)^2 ≤ 4 := by
    nlinarith [Real.sq_sqrt hu.le,Real.sq_sqrt hv.le,sq_nonneg (Real.sqrt u-Real.sqrt v)]
  have hj : (u-v)^2 ≤ (Real.sqrt u-Real.sqrt v)^2*4 := by
    have he : u-v = (Real.sqrt u-Real.sqrt v)*(Real.sqrt u+Real.sqrt v) := by
      rw [mul_comm,← sq_sub_sq,Real.sq_sqrt hu.le,Real.sq_sqrt hv.le]
    rw [he,mul_pow]
    exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)
  nlinarith [sq_nonneg (Real.sqrt (1-u)-Real.sqrt (1-v))]

end BoundaryDomains.Bounds.Local
