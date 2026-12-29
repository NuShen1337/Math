import Statement.Inverse.MatrixDiagrams.DiagramData
import Statement.Inverse.Transfer.ExpressionData

/-! # Reading multiplication, addition, unit and adjoint from the diagram -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem equation_read [Ring K] [StarRing K] (c : ℂ →+* K) (X : I → K) (f g : Expr I) :
    ringValue c X (RankRing.difference f g) = 0 ↔ ringValue c X f = ringValue c X g := by
  simp [RankRing.difference,ringValue,← sub_eq_add_neg,sub_eq_zero]

theorem diagram_read [Ring R] [StarRing R] [Ring K] [StarRing K] (c : ℂ →+* K)
    (b : R → ℕ) (X : R × Bool → K) (he : ∀ j, ringValue c X (relations b j) = 0) :
    ∃ φ : R →+* K, ∀ r, φ (star r) = star (φ r) := by
  let f (r : R) := ringValue c X (nameValue b r)
  have h1 : f 1 = 1 := by
    have h := (equation_read c X _ _).mp (he (.inl ()))
    simpa only [ringValue,Rat.cast_one,map_one] using h
  have ha (r s : R) : f (r+s) = f r + f s :=
    (equation_read c X _ _).mp (he (.inr (.inl (r,s))))
  have hm (r s : R) : f (r*s) = f r * f s :=
    (equation_read c X _ _).mp (he (.inr (.inr (.inl (r,s)))))
  have h0 : f 0 = 0 := by
    have h := ha 0 0
    rw [zero_add] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  exact ⟨{ toFun := f, map_one' := h1, map_mul' := hm, map_zero' := h0, map_add' := ha },fun r => (equation_read c X _ _).mp (he (.inr (.inr (.inr r))))⟩

end BoundaryDomains.RankRing
