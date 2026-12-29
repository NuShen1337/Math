import Statement.Bounds.Panel.BoxData

/-! # The free block coordinate of a full-rank test is onto -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

open Reader
variable {I L J R K : Type} {d s n m : ℕ} {F : Coeff}
  {A B C : Block ℂ d s} {P Q U : Square d} {Z : I → Block ℂ d s}
  {f g : I → Square s}

theorem factor_surjective {Y : Block ℂ s d} (hr : P.rank = s) (he : P = A * Y) :
    ∃ B : Block ℂ d s, Y * B = 1 := by
  have hle : s ≤ Y.rank := hr.symm.trans_le (he ▸ rank_mul_le_right A Y)
  have heq : Y.rank = s := le_antisymm (by simpa using rank_le_card_height Y) hle
  apply Matrix.mulVec_surjective_iff_exists_right_inverse.mp
  change Function.Surjective Y.mulVecLin
  rw [← LinearMap.range_eq_top]
  exact Submodule.eq_top_of_finrank_eq (by rw [← Matrix.rank,heq];simp)

theorem column_fixed {Y : Block ℂ s d} (hp : IsProjection P) (hr : P.rank = s)
    (he : P = A*Y) : P*A = A := by
  obtain ⟨B,hb⟩ := factor_surjective hr he
  have e : P*B = A := by rw [he,Matrix.mul_assoc,hb,Matrix.mul_one]
  rw [← e,← Matrix.mul_assoc,hp.idem]

end BoundaryDomains.Bounds.Panels
