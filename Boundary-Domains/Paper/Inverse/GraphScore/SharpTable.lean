import Statement.Inverse.GraphScore.SharpData

/-! # A data projection fits the ten complement edges and the sign edge -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

variable (L : J → Row V) (P : Table (Node L) d) (X : Table J d)

theorem complement_edge (j : J) (i : Axis) (hi : i ≠ 0) :
    (setup L).control (otherAxis L j i) (Wnode L j) := by
  exact Or.inl (Or.inl ⟨some (Wsite L j),i,0,hi,rfl,rfl⟩)

theorem sharp_fits (hp : Fits .complex (setup L).control 0 P)
    (hx : ∀ j, IsProjection (X j)) (he : ∀ j, P (Wnode L j) * X j = X j)
    (ht : ∀ j, ‖P (Tnode L j) * X j‖ ≤ z) (hz : 0 ≤ z) :
    Fits .complex (sharpEdge L) z (Sum.elim P X) := by
  constructor
  · rintro (x|j)
    · exact hp.proj x
    · exact hx j
  · exact fun _ _ _ => trivial
  · rintro (a|j) (b|k) hab
    · exact (hp.edge _ _ hab).trans hz
    · rcases hab with rfl|⟨i,hi,rfl⟩
      · exact ht k
      · have hv := norm_le_zero_iff.mp (hp.edge _ _ (complement_edge L k i hi))
        change ‖P (otherAxis L k i) * X k‖ ≤ z
        rw [← he,← Matrix.mul_assoc,hv,Matrix.zero_mul,norm_zero]
        exact hz
    · exact False.elim hab
    · exact False.elim hab

end BoundaryDomains.Compiler
