import Statement.Foundations.OrbitResidual.OrbitCounts
import Theoretical.Foundations.Correction.CoordinateFrame
import Theoretical.Foundations.Corners.ResidualAlgebra

/-! # Translation of one coordinate by the cyclic permutation -/

noncomputable section
namespace BoundaryDomains.CyclicCost

open Matrix Finset Residual Correction
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {s d : ℕ} {z : ℝ}

theorem step_unitary (s : ℕ) [NeZero s] : step s ∈ unitary (Square s) := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  ext i j
  simp [step,Matrix.mul_apply,mul_ite,one_apply,eq_comm]

theorem step_pow [NeZero s] (k : ℕ) (hk : k < s) (i j : Fin s) :
    (step s ^ k) i j = if i = j + (⟨k,hk⟩:Fin s) then 1 else 0 := by
  induction k generalizing i j with
  | zero => simp [one_apply,show (⟨0,hk⟩:Fin s) = 0 from rfl]
  | succ k ih =>
    rw [pow_succ,Matrix.mul_apply]
    have hlt : k < s := by omega
    simp only [ih hlt]
    have he : (⟨k+1,hk⟩:Fin s) = (⟨k,hlt⟩:Fin s)+1 := by
      apply Fin.ext
      change k+1 = (k + 1%s)%s
      rw [Nat.mod_eq_of_lt (by omega : 1 < s),Nat.mod_eq_of_lt hk]
    rw [he]
    simp [step,mul_ite,add_comm,add_left_comm]

theorem translated [NeZero s] (k : Fin s) :
    step s ^ k.val * line (0:Fin s) * (step s ^ k.val)ᴴ = line k := by
  ext i j
  rw [line,line,Matrix.mul_apply,sum_eq_single (0:Fin s)]
  · simp [Matrix.mul_single_apply_same,Matrix.single_apply,step_pow k.val k.isLt,
      eq_comm,-Matrix.conjTranspose_pow]
    by_cases h : k=i <;> simp [h]
  · intro a _ ha
    rw [Matrix.mul_single_apply_of_ne (1:ℂ) _ _ _ _ ha,zero_mul]
  · simp

theorem residual_zero (s : ℕ) [NeZero s] :
    residual s (step s) (reflect (1-line (0:Fin s))) = 0 := by
  rw [residual,half_reflect,sub_sub_cancel]
  simp only [translated]
  unfold line
  rw [Matrix.sum_single_one,sub_self]

end BoundaryDomains.CyclicCost
