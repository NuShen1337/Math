import Theoretical.Bounds.Letters.TileAction

/-! # The two multiplication stages leave no free choice in an output product -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

open Panels Program
variable {H O : Type} {D : Table H s}

variable {X : Table (Symbol H) s} {A : Terms H O}

theorem tile_read (h : Action F (productSystem A) X) (p : Tile H) :
    X (tile p) = tileVal (plain X) p := by
  rw [← h.product (tileLeft p) (tileRight p) (tile p) (Or.inr (Or.inl ⟨p,rfl,rfl,rfl⟩))]
  rcases p with _|⟨x,y⟩
  · change X (productSystem A).id * X (productSystem A).id = 1
    rw [h.unit,mul_one]
  · rw [tileLeft,tileRight,negative h]
    rfl

theorem pair_read (h : Action F (productSystem A) X) (p q : Tile H) :
    X (pair p q) = (tileVal (plain X) p)ᴴ * tileVal (plain X) q := by
  rw [← h.product (tile (revTile p)) (tile q) (pair p q) (Or.inr (Or.inr ⟨p,q,rfl,rfl,rfl⟩)),
    tile_read h,tile_read h,reverse_value]

theorem bill_read [Fintype O] (h : Action F (productSystem A) X) :
    bill (productSystem A) X =
    ∑ i, Reader.flip (A.sign i) ((tileVal (plain X) (A.fst i))ᴴ * tileVal (plain X) (A.snd i)) := by
  exact sum_congr rfl fun i _ => congrArg (Reader.flip (A.sign i)) (pair_read h _ _)

end BoundaryDomains.Bounds.Capacity
