import Statement.Inverse.Programs.RoundData
import Theoretical.Inverse.Orders.Cover
import Theoretical.Foundations.HermitianForms.DiagonalMetric

/-! # Reserving the first coordinate of a matrix for the next matched pair -/

noncomputable section
namespace BoundaryDomains.Rounding

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d : ℕ} {A B C D E : Square d} {x y t u : ℝ}

theorem zero_ne_next (i : Fin d) : 0 ≠ i.succ := by
  exact (Fin.succ_ne_zero i).symm

theorem push_zero_left (A : Square d) (j : Fin (d+1)) : push d A 0 j = 0 := by
  change (shift d * A * (shift d)ᴴ) 0 j = 0
  simp [Matrix.mul_apply,shift,zero_ne_next]

theorem push_zero_right (A : Square d) (i : Fin (d+1)) : push d A i 0 = 0 := by
  change (shift d * A * (shift d)ᴴ) i 0 = 0
  simp [Matrix.mul_apply,shift,zero_ne_next]

theorem push_succ (A : Square d) (i j : Fin d) : push d A i.succ j.succ = A i j := by
  change (shift d * A * (shift d)ᴴ) i.succ j.succ = _
  simp [Matrix.mul_apply,shift,ite_mul,mul_ite]

theorem push_one (d : ℕ) : push d 1 = 1 - head d := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [push_zero_left,push_zero_right,push_succ,head,zero_ne_next,Matrix.one_apply]

theorem push_diag (x : Fin (d+1) → ℝ) :
    diagReal x = x 0 • head d + push d (diagReal (fun i => x i.succ)) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [diagReal,push_zero_left,push_zero_right,push_succ,head,zero_ne_next,diagonal_apply]

theorem push_head (d : ℕ) :
    push (d+1) (head d) = Matrix.single (0 : Fin (d+1)).succ (0 : Fin (d+1)).succ 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [push_zero_left,push_zero_right,push_succ,head,single_apply,-Fin.succ_zero_eq_one,-Fin.succ_zero_eq_one']

theorem push_psd (hA : A.PosSemidef) : (push d A).PosSemidef := by
  exact hA.mul_mul_conjTranspose_same _

theorem head_psd (d : ℕ) : (head d).PosSemidef := by
  have h : head d * (head d)ᴴ = head d := by simp [head]
  exact h ▸ posSemidef_self_mul_conjTranspose (head d)

theorem push_rank (A : Square d) : (push d A).rank ≤ A.rank := by
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem scalar_rank (d : ℕ) (x : ℝ) : (x • head d).rank ≤ 1 := by
  let u : Block ℂ (d+1) 1 := single 0 0 1
  have he : x • head d = (x • u) * uᴴ := by rw [Matrix.smul_mul]; simp [u,head]
  rw [he]
  exact (rank_mul_le_left _ _).trans (by simpa using rank_le_card_width (x • u))

theorem head_rank (d : ℕ) : (head d).rank ≤ 1 := by
  simpa using scalar_rank d 1

theorem scalar_effect (d : ℕ) (hx : 0 ≤ x) (hx' : x ≤ 1) : Effect (x • head d) := by
  refine ⟨(head_psd _).smul hx,?_⟩
  have h := (push_psd (PosSemidef.one : (1 : Square d).PosSemidef)).add
    ((head_psd d).smul (sub_nonneg.mpr hx'))
  rwa [push_one,sub_smul,one_smul,sub_add_sub_cancel] at h

end BoundaryDomains.Rounding
