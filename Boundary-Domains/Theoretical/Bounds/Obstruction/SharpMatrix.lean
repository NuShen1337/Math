import Statement.Bounds.GramTree.SharpTree
import Theoretical.Foundations.Tables.Edge
import Theoretical.Foundations.Coefficients.FieldArithmetic

/-! # An augmented identity and its one-dimensional Schur complement -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder ComplexConjugate

variable {F : Coeff} {d k m n r : ℕ} {x y z t : ℂ} {a b c : ℚ}
  {A P Q : Square d} {U W Y : Block ℂ d 1}

variable {D : Block ℂ n 1}

theorem last_rank (D : Block ℂ n 1) (hx : 0 < x) : (lastGram D x).rank = n+1 := by
  have h : (lastGram D x).det ≠ 0 := by
    unfold lastGram
    rw [Matrix.det_fromBlocks_one₁₁,add_sub_cancel_left,Matrix.det_smul,
      Matrix.det_one,Fintype.card_fin,pow_one,mul_one]
    exact hx.ne'
  rw [Matrix.rank_of_det_ne_zero h,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]

theorem last_positive (D : Block ℂ n 1) (hx : 0 < x) : (lastGram D x).PosSemidef := by
  let _ : Invertible (1 : Square n) := invertibleOne
  apply (Matrix.PosDef.fromBlocks₁₁ _ _ Matrix.PosDef.one).mpr
  rw [inv_one,Matrix.mul_one,add_sub_cancel_left]
  exact Matrix.PosDef.one.posSemidef.smul hx.le

theorem last_entries (hd : Entries F D) (hx : F.admits x) : Entries F (lastGram D x) := by
  intro i j
  cases i <;> cases j
  · exact admits_one_matrix F _ _
  · exact hd _ _
  · exact Coeff.conj (hd _ _)
  exact Coeff.add (Coeff.product (A:=Dᴴ) (fun i j => Coeff.conj (hd j i)) hd _ _)
    (Coeff.mul hx (admits_one_matrix F _ _))

end BoundaryDomains.Bounds.Bag
