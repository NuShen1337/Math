import Theoretical.Bounds.GramTree.TreeBag
import Theoretical.Foundations.Tables.Edge

/-! # One bag over the embedded coefficient field -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder ComplexConjugate

variable {F : Coeff} {d k m n r : ℕ} {x y z t : ℂ} {a b c : ℚ}
  {A P Q : Square d} {U W Y : Block ℂ d 1}

variable {ι : Type} [Fintype ι] {M N : Matrix ι ι ℂ} {E : Matrix ι (Fin 1) ℂ}
  {R : Matrix (Fin 1) ι ℂ} {Z : Matrix (Fin d) ι ℂ}

theorem one_bag (meyer : MeyerDiagonal) (h : M.PosSemidef) (hf : Entries F M)
    (hd : M.rank + extra F ≤ d) :
    ∃ Z : Matrix (Fin d) ι ℂ, Entries F Z ∧ Zᴴ*Z = M := by
  obtain ⟨Z,hz,_,hm⟩ := inside_bag meyer h hf (projection_one d)
    (admits_one_matrix F) (by simpa only [Matrix.rank_one,Fintype.card_fin] using hd)
  exact ⟨Z,hz,hm⟩

end BoundaryDomains.Bounds.Bag
