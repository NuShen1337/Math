import Statement.Bounds.GramTree.SharpTree
import Theoretical.Bounds.Obstruction.LastCoordinates

/-! # Extracting the forced length from any realization -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder ComplexConjugate

variable {F : Coeff} {d k m n r : ℕ} {x y z t : ℂ} {a b c : ℚ}
  {A P Q : Square d} {U W Y : Block ℂ d 1}

theorem last_blocks {D : Block ℂ n 1} (h : d ∈ sizes F (lastGram D x)) :
    ∃ (B : Block ℂ d n) (Z : Block ℂ d 1), Entries F B ∧ Entries F Z ∧
      Bᴴ*B = 1 ∧ Bᴴ*Z = D ∧ Zᴴ*Z = Dᴴ*D+x • (1 : Square 1) := by
  obtain ⟨Y,hf,hy⟩ := h
  refine ⟨Y.submatrix id Sum.inl,Y.submatrix id Sum.inr,
    fun _ _ => hf _ _,fun _ _ => hf _ _,?_,?_,?_⟩
  · ext i j
    exact congrArg (fun G => G (Sum.inl i) (Sum.inl j)) hy
  · ext i j
    exact congrArg (fun G => G (Sum.inl i) (Sum.inr j)) hy
  ext i j
  exact congrArg (fun G => G (Sum.inr i) (Sum.inr j)) hy

theorem forced_length {D : Block ℂ n 1} (hd : Entries F D)
    (h : d ∈ sizes F (lastGram D x)) (hy : F.admits y) (hc : star y*y*x = 7) :
    n+1+extra F ≤ d := by
  obtain ⟨B,Z,hb,hz,hi,he,hg⟩ := last_blocks h
  have ht : Zᴴ*B = Dᴴ := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using congrArg conjTranspose he
  apply scaled_obstruction (U:=Z-B*D) hb
    (fun i j => Coeff.sub (hz i j) (Coeff.product hb hd i j)) hi _ _ hy hc
  · rw [Matrix.mul_sub,he,← Matrix.mul_assoc,hi,Matrix.one_mul,sub_self]
  rw [conjTranspose_sub,conjTranspose_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    ← Matrix.mul_assoc Zᴴ,ht,hg,add_sub_cancel_left,Matrix.mul_assoc,he,
    Matrix.mul_assoc Dᴴ,← Matrix.mul_assoc Bᴴ,hi,Matrix.one_mul,sub_self,sub_zero]

end BoundaryDomains.Bounds.Bag
