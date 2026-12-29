import Theoretical.Bounds.Placement.FieldMask
import Theoretical.Inverse.Forms.RepeatMap

/-! # Repetition preserves a coordinate support and the denominator restriction -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Panels Program
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem amp_at (P : Square d) (i j : Fin d) (u v : Fin n) :
    amplify n P (finProdFinEquiv (i,u)) (finProdFinEquiv (j,v)) =
      if u = v then P i j else 0 := by
  rw [← Factor.repeat_eq,Factor.repeat_entry]

theorem lift_coordinate (n : ℕ) (h : coordinate P) : coordinate (amplify n P) := by
  obtain ⟨ha,hb⟩ := (coordinate_iff _).mp h
  rw [coordinate_iff]
  constructor
  · intro x y e
    obtain ⟨⟨i,u⟩,rfl⟩ := (finProdFinEquiv : Fin d × Fin n ≃ Fin (d*n)).surjective x
    obtain ⟨⟨j,v⟩,rfl⟩ := (finProdFinEquiv : Fin d × Fin n ≃ Fin (d*n)).surjective y
    rw [amp_at]
    split
    · apply ha
      intro h
      exact e (by congr)
    · rfl
  · intro x
    obtain ⟨⟨i,u⟩,rfl⟩ := (finProdFinEquiv : Fin d × Fin n ≃ Fin (d*n)).surjective x
    rw [amp_at,ite_eq_left rfl]
    exact hb i

theorem lift_local (n : ℕ) (h : localized p P) : localized p (amplify n P) := by
  intro x y
  obtain ⟨⟨i,u⟩,rfl⟩ := (finProdFinEquiv : Fin d × Fin n ≃ Fin (d*n)).surjective x
  obtain ⟨⟨j,v⟩,rfl⟩ := (finProdFinEquiv : Fin d × Fin n ≃ Fin (d*n)).surjective y
  rw [amp_at]
  split
  · exact h i j
  · exact ⟨0,Congruence.local_zero p,by simp⟩

end BoundaryDomains.Bounds.Capacity
