import Statement.Bounds.GramTree.BagCompletion

/-! # A full-rank bag with one prescribed residual length -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder ComplexConjugate

variable {F : Coeff} {d k m n r : ℕ} {x y z t : ℂ} {a b c : ℚ}
  {A P Q : Square d} {U W Y : Block ℂ d 1}

def lastGram (D : Block ℂ n 1) (x : ℂ) : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℂ :=
  fromBlocks 1 D Dᴴ (Dᴴ*D+x • (1 : Square 1))

def sizes {ι : Type} (F : Coeff) (M : Matrix ι ι ℂ) : Set ℕ :=
  {d | ∃ Z : Matrix (Fin d) ι ℂ, Entries F Z ∧ Zᴴ*Z = M}

def scalarUnit (n : ℕ) : Block ℂ (n+1) 1 :=
  ((3:ℂ)/4) • (1 : Square (n+1)).submatrix id (fun _ => (0 : Fin (n+1)))

end BoundaryDomains.Bounds.Bag
