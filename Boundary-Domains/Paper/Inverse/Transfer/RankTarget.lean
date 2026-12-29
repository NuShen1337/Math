import Theoretical.Inverse.Transfer.ExtractModel

/-! # Transport through an arbitrary unital star-ring homomorphism -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem transfer_by_map [Ring R] [StarRing R] [Fintype J] (c : ℂ →+* R)
    (h : MapsToRank R) (L : J → Expr I) (X : I → R) (hx : ∀ v, X v ∈ unitary R)
    (he : ∀ j, ringValue c X (L j) = 0) : Nonempty (RankModel .complex L) := by
  obtain ⟨D,φ,hφ⟩ := h
  refine quotient_model (D:=D) (X:=fun v => φ (X v)) (fun v => unitary_map φ hφ (hx v)) L ?_
  intro j
  rw [← polynomial_map c _ φ hφ X,he,map_zero]

end BoundaryDomains.RankRing
