import Statement.Inverse.Repair.SynthesisData
import Theoretical.Inverse.Axes.AxisFrame

/-! # Block identities for eleven projection ranges of possibly different dimensions -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

variable {P : Table Axis d} {V₀ : Forms.Frame (11*d)} {B : Square (11*d)}

variable (h : ∀ i, IsProjection (P i))

include h in
theorem lift_gram (i j : Axis) :
    (liftAxis P i)ᴴ * liftAxis P j = if i = j then P i else 0 := by
  rw [liftAxis,liftAxis,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (standard d i)ᴴ,
    (standard_orthogonal d).gram,(h i).hermitian]
  split
  · subst j
    rw [Matrix.one_mul,(h i).idem]
  · rw [Matrix.zero_mul,Matrix.mul_zero]

include h in
theorem lift_support (i : Axis) : liftAxis P i * P i = liftAxis P i := by
  rw [liftAxis,Matrix.mul_assoc,(h i).idem]

include h in
theorem lift_contract (i : Axis) : ‖liftAxis P i‖ ≤ 1 := by
  have hs := (h i).norm_le_one
  rw [← show (liftAxis P i)ᴴ * liftAxis P i = P i by rw [lift_gram h,ite_eq_left rfl],
    l2_opNorm_conjTranspose_mul_self] at hs
  nlinarith [norm_nonneg (liftAxis P i)]

include h in
theorem synth_lift (i : Axis) : synth P * liftAxis P i = standard d 0 * P i := by
  rw [synth,Matrix.mul_assoc,conjTranspose_sum,Matrix.sum_mul,Finset.sum_eq_single i]
  · rw [lift_gram h,ite_eq_left rfl]
  · intro j _ hn
    rw [lift_gram h,ite_eq_right hn]
  · simp

include h in
theorem gram_lift (i : Axis) :
    ((synth P)ᴴ * synth P - 1) * liftAxis P i =
      ∑ j ∈ Finset.univ.erase i, liftAxis P j * (P j * P i) := by
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,synth_lift h]
  have ht : (synth P)ᴴ * (standard d 0 * P i) = ∑ j, liftAxis P j * (P j * P i) := by
    rw [synth,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc (standard d 0)ᴴ,(standard_orthogonal d).iso,Matrix.one_mul,Matrix.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [← Matrix.mul_assoc,lift_support h]
  rw [ht,← Finset.sum_erase_add _ _ (Finset.mem_univ i),(h i).idem,lift_support h,
    add_sub_cancel_right]

end BoundaryDomains.Compiler
