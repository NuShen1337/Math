import Theoretical.Inverse.RankIdeal.RankIdeal

/-! # The quotient involution is represented by coordinate adjoints -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

instance rankStar (D : Tower) : Star D.Space where
  star X := D.reduce (star (Quotient.out X))

theorem reduce_star (D : Tower) (A : D.Rows) : star (D.reduce A) = D.reduce (star A) := by
  apply (reduce_eq D _ _).mpr
  have h := ((reduce_eq D _ _).mp (reduce_out D (D.reduce A))).adjoint
  rwa [star_sub] at h

instance rankStarRing (D : Tower) : StarRing D.Space where
  star_involutive := by
    intro X
    obtain ⟨A,rfl⟩ := reduce_onto D X
    rw [reduce_star,reduce_star,star_star]
  star_mul := by
    intro X Y
    obtain ⟨A,rfl⟩ := reduce_onto D X
    obtain ⟨B,rfl⟩ := reduce_onto D Y
    rw [← map_mul,reduce_star,star_mul,map_mul,reduce_star,reduce_star]
  star_add := by
    intro X Y
    obtain ⟨A,rfl⟩ := reduce_onto D X
    obtain ⟨B,rfl⟩ := reduce_onto D Y
    rw [← map_add,reduce_star,star_add,map_add,reduce_star,reduce_star]

def PreservesStar {R S : Type} [Ring R] [Ring S] [StarRing R] [StarRing S]
    (φ : R →+* S) : Prop := ∀ x, φ (star x) = star (φ x)

def MapsToRank (R : Type) [Ring R] [StarRing R] : Prop :=
  ∃ (D : Tower) (φ : R →+* D.Space), PreservesStar φ

end BoundaryDomains.RankRing
