import Statement.Inverse.FreeFrame.StackData

/-! # The Gram matrix of a stack is the sum of its block Gram matrices -/

noncomputable section
namespace BoundaryDomains.Column

open Matrix Program
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {b d : ℕ} {Y : Table (Fin b) d} {P Q : Square d}

theorem flat_inverse (Y : Table (Fin b) d) : blocks (flat Y) = Y := by
  ext i r j
  simp only [blocks,flat,Matrix.of_apply,Equiv.symm_apply_apply]

theorem blocks_inverse (X : Block ℂ (b*d) d) : flat (blocks X) = X := by
  ext i j
  simp only [blocks,flat,Matrix.of_apply,Equiv.apply_symm_apply,Prod.mk.eta]

theorem flat_right (Y : Table (Fin b) d) (P : Square d) :
    flat (fun i => Y i * P) = flat Y * P := by
  ext i j
  simp [flat,Matrix.mul_apply]

theorem flat_gram (Y : Table (Fin b) d) :
    (flat Y)ᴴ * flat Y = ∑ i, (Y i)ᴴ * Y i := by
  ext i j
  rw [Matrix.mul_apply,Matrix.sum_apply,← Equiv.sum_comp
    (finProdFinEquiv : Fin b × Fin d ≃ Fin (b*d)),Fintype.sum_prod_type]
  simp only [flat,Matrix.of_apply,Equiv.symm_apply_apply,Matrix.conjTranspose_apply,Matrix.mul_apply]

theorem inclusion_gram (i : Fin b) :
    (flat (inclusion (d := d) i))ᴴ * flat (inclusion (d := d) i) = 1 := by
  rw [flat_gram,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp [inclusion]
  · intro j _ hj
    simp [inclusion,hj]

theorem right_gram (Y : Table (Fin b) d) (h : ∑ i, (Y i)ᴴ * Y i = 1) (P : Square d) :
    (∑ i, (Y i * P)ᴴ * (Y i * P)) = Pᴴ * P := by
  rw [← flat_gram (fun i => Y i * P),flat_right,conjTranspose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc (flat Y)ᴴ,flat_gram,h,Matrix.one_mul]

end BoundaryDomains.Column
