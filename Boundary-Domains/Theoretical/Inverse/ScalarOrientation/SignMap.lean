import Theoretical.Inverse.ScalarOrientation.FrameMap

/-! # The corner gives a unital star-ring map for the entire source ring -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {D : Tower}

theorem FrameChoice.compress_map {R : Type} [Ring R] [StarRing R] {φ : R →+* D.Space}
    (F : FrameChoice D) (hφ : PreservesStar φ)
    (hc : ∀ x, Commute (D.reduce F.projection) (φ x)) :
    ∃ ψ : R →+* F.target.Space, PreservesStar ψ ∧
      ∀ x (A : D.Rows), D.reduce A = φ x → ψ x = F.target.reduce (F.read A) := by
  choose A hA using fun x => reduce_onto D (φ x)
  let ψ : R →+* F.target.Space :=
    { toFun := fun x => F.target.reduce (F.read (A x))
      map_zero' := by
        have hz : F.read 0 = 0 := by
          funext i
          simp [FrameChoice.read]
        rw [F.read_eq (A := A 0) (B := 0) (by rw [hA,map_zero,map_zero]),hz,map_zero]
      map_one' := by
        rw [F.read_eq (A := A 1) (B := 1) (by rw [hA,map_one,map_one]),F.read_one,map_one]
      map_add' := by
        intro x y
        rw [F.read_eq (A := A (x+y)) (B := A x + A y) (by rw [hA,map_add,map_add,hA,hA]),F.read_add,map_add]
      map_mul' := by
        intro x y
        rw [F.read_eq (A := A (x*y)) (B := A x * A y) (by rw [hA,map_mul,map_mul,hA,hA]),
          F.read_mul _ _ (by rw [hA]; exact hc y)] }
  refine ⟨ψ,?_,fun x B hb => F.read_eq ((hA x).trans hb.symm)⟩
  intro x
  change F.target.reduce (F.read (A (star x))) = star (F.target.reduce (F.read (A x)))
  rw [reduce_star,← F.read_star]
  exact F.read_eq (by rw [hA,hφ,← reduce_star,hA])

end BoundaryDomains.RankRing
