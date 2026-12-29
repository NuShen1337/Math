import Mathlib.LinearAlgebra.Matrix.PosDef
import Statement.Bounds.GramTree.GramTreeData

/-! # Complete principal matrices in parent-before-child order -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder ComplexConjugate

variable {F : Coeff} {d k m n r : ℕ} {x y z t : ℂ} {a b c : ℚ}
  {A P Q : Square d} {U W Y : Block ℂ d 1}

variable {ι : Type}

def principal (s : Finset ι) (M : Matrix ι ι ℂ) : Matrix s s ℂ :=
  M.submatrix Subtype.val Subtype.val

structure Compatible (F : Coeff) (s : ℕ → Finset ι) (M : ℕ → Matrix ι ι ℂ)
    (n : ℕ) : Prop where
  field : ∀ j < n, Entries F (principal (s j) (M j))
  positive : ∀ j < n, (principal (s j) (M j)).PosSemidef
  parent : ∀ j < n, 0 < j → ∃ p < j,
    (∀ i ∈ s j, (∃ k < j, i ∈ s k) → i ∈ s p) ∧
    (∀ i ∈ s j, i ∈ s p → ∀ l ∈ s j, l ∈ s p → M p i l = M j i l)

def height (s : ℕ → Finset ι) (M : ℕ → Matrix ι ι ℂ) (n : ℕ) : ℕ :=
  (Finset.range n).sup fun j => (principal (s j) (M j)).rank

def rows (F : Coeff) (s : ℕ → Finset ι) (M : ℕ → Matrix ι ι ℂ) (n : ℕ) : Set ℕ :=
  {d | ∃ Z : Matrix (Fin d) ι ℂ, Entries F Z ∧
    ∀ j < n, ∀ i ∈ s j, ∀ l ∈ s j, (Zᴴ*Z) i l = M j i l}

end BoundaryDomains.Bounds.Bag
