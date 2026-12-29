import Statement.Inverse.AmplifiedCorners.ProductBlocks

/-! # Coordinates, adjoints and normalized traces of finite blocks -/

noncomputable section
namespace BoundaryDomains.Tracial.Blocks

open Matrix Finset Filter Topology Program
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {k n : ℕ}

theorem entry (X : Matrix (Fin k) (Fin k) (Square n))
    (i j : Fin k) (a b : Fin n) :
    flatten k n X (finProdFinEquiv (i,a)) (finProdFinEquiv (j,b)) = X i j a b := by
  change X (finProdFinEquiv.symm (finProdFinEquiv (i,a))).1
    (finProdFinEquiv.symm (finProdFinEquiv (j,b))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i,a))).2
    (finProdFinEquiv.symm (finProdFinEquiv (j,b))).2 = _
  simp

theorem atSize_entry (X : Panel k) (i j : Fin k) (a b : Fin n) :
    atSize k n X (finProdFinEquiv (i,a)) (finProdFinEquiv (j,b)) = (X i j).val n a b :=
  entry ((level n).mapMatrix X) i j a b

theorem atSize_star (X : Panel k) (n : ℕ) :
    atSize k n (star X) = star (atSize k n X) := by
  ext r s
  obtain ⟨⟨i,a⟩,rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨j,b⟩,rfl⟩ := finProdFinEquiv.surjective s
  rw [atSize_entry,Matrix.star_apply,Matrix.star_apply,atSize_entry]
  rfl

theorem atSize_trace (X : Panel k) (n : ℕ) :
    (atSize k n X).trace = ∑ i, ((X i i).val n).trace := by
  rw [Matrix.trace,← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
  simp only [Matrix.diag_apply,atSize_entry,Matrix.trace]

end BoundaryDomains.Tracial.Blocks
